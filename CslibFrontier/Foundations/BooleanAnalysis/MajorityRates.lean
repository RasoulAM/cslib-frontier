/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ArcsinSeries
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.BooleanAnalysis.MajorityInfluence
import CslibFrontier.Foundations.BooleanAnalysis.MajorityPeres
import CslibFrontier.Foundations.BooleanAnalysis.MajorityStability
import CslibFrontier.Foundations.BooleanAnalysis.PeresSharpGlobal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative asymptotic rates for Majority and equal-coefficient functions

Using the Wallis product bounds on the central binomial coefficients
(`Real.two_div_le_sq_centralBinom_div_four_pow` and `Real.sq_centralBinom_div_four_pow_le` in
`Foundations.Analysis.SpecialFunctions.ArcsinSeries`), this module establishes explicit
non-asymptotic and `O(·)` error bounds for the coordinate influence, degree-1 weight, and total
influence of majority, completing [O'Donnell, Theorem 2.33, Exercise 2.22, and
Exercise 2.24][ODonnell2014]:

* **Exercise 2.22(b)–(e)** (odd `n = 2 m + 1`):
  * `BitString.influence_signVal_majority_succ_lt`: `Inf_i[Maj_{2(m+1)+1}] < Inf_j[Maj_{2m+1}]`.
  * `BitString.influence_signVal_majority_mem_Icc`:
    `√(2 / (π n)) ≤ Inf_i[Maj_n] ≤ √(2 / (π n)) * (1 + 1 / n)` (with nonnegative `O(n^{-3/2})`
    error).
  * `BitString.levelWeight_one_signVal_majority_mem_Icc`:
    `2 / π ≤ W^1[Maj_n] ≤ (2 / π) * (1 + 2 / n)`.
  * `BitString.totalInfluence_signVal_majority_odd_mem_Icc`:
    `√(2 / π) √n ≤ I[Maj_n] ≤ √(2 / π) √n + √(2 / π) / √n`.
* **Exercise 2.22(f)** (even `n = 2(m + 1)`, arbitrary tie-breaking on balanced inputs):
  * `BitString.totalInfluence_eq_majority_of_even_majority`: every even-`n` majority function `f`
    satisfies `I[f] = I[Maj_{n-1}]` regardless of how ties at weight `n / 2` are broken.
  * `BitString.abs_totalInfluence_sub_sqrt_le_of_even_majority`:
    `|I[f] - √(2 / π) √n| ≤ 2 √(2 / π) / √n`.
* **Theorem 2.33** (all `n ≥ 1`):
  * `BitString.abs_totalInfluence_majority_sub_sqrt_le`:
    `|I[Maj_n] - √(2 / π) √n| ≤ 2 √(2 / π) / √n` for all `n ≥ 1`.
  * `BitString.totalInfluence_majority_sub_isBigO`:
    `I[Maj_n] - √(2 / π) √n = O(n^{-1/2})`.
* **Exercise 2.24** (`O(1/n)` quantitative rate in Proposition 2.58):
  * `BitString.abs_fourierCoeff_singleton_le_of_fourierCoeff_singleton_eq`:
    `|f̂({i})| ≤ √(2 / (π n)) * (1 + 1 / n)` when all degree-1 Fourier coefficients are equal.
  * `BitString.levelWeight_one_le_two_div_pi_add_of_fourierCoeff_singleton_eq`:
    `W^1[f] ≤ 2 / π + 6 / (π n)` for all `n ≥ 1` when all degree-1 Fourier coefficients are
    equal.

## Main results

* `Cslib.BitString.influence_signVal_majority_succ_lt`,
  `Cslib.BitString.influence_signVal_majority_mem_Icc`,
  `Cslib.BitString.levelWeight_one_signVal_majority_mem_Icc`,
  `Cslib.BitString.totalInfluence_signVal_majority_odd_mem_Icc`,
  `Cslib.BitString.totalInfluence_eq_majority_of_even_majority`,
  `Cslib.BitString.abs_totalInfluence_sub_sqrt_le_of_even_majority`: Exercise 2.22(b)–(f).
* `Cslib.BitString.abs_totalInfluence_majority_sub_sqrt_le`,
  `Cslib.BitString.totalInfluence_majority_sub_isBigO`: Theorem 2.33 quantitative `O(n^{-1/2})`
  rate.
* `Cslib.BitString.abs_fourierCoeff_singleton_le_of_fourierCoeff_singleton_eq`,
  `Cslib.BitString.levelWeight_one_le_two_div_pi_add_of_fourierCoeff_singleton_eq`: Exercise 2.24.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §2.3 Theorem 2.33 (p. 51),
  §2.6 Exercises 2.22 and 2.24 (pp. 62–63).
-/

public section

namespace Cslib.BitString

open Asymptotics Filter Finset Function Real
open scoped BigOperators

/-! ### Odd majority: Exercise 2.22(b)–(e) -/

private theorem influence_signVal_majority_eq_centralBinom {m : ℕ} (i : Fin (2 * m + 1)) :
    influence i (fun x => signVal (majority (2 * m + 1) x)) =
      (Nat.centralBinom m : ℝ) / 4 ^ m := by
  rw [influence_eq_fourierCoeff_singleton_of_monotone monotone_majority,
    fourierCoeff_signVal_majority_singleton, Nat.centralBinom_eq_two_mul_choose]

/-- **Exercise 2.22(b)**: the coordinate influence of odd majority is strictly decreasing in odd
dimension `n = 2 m + 1` [O'Donnell, Exercise 2.22(b)][ODonnell2014]. -/
theorem influence_signVal_majority_succ_lt (m : ℕ) (i : Fin (2 * (m + 1) + 1))
    (j : Fin (2 * m + 1)) :
    influence i (fun x => signVal (majority (2 * (m + 1) + 1) x)) <
      influence j (fun x => signVal (majority (2 * m + 1) x)) := by
  rw [influence_signVal_majority_eq_centralBinom, influence_signVal_majority_eq_centralBinom,
    centralBinom_div_four_pow_succ]
  have hpos : (0 : ℝ) < (Nat.centralBinom m : ℝ) / 4 ^ m := by
    have hc : 0 < Nat.centralBinom m := Nat.centralBinom_pos m
    positivity
  have hfrac : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  nlinarith

/-- **Exercise 2.22(c)**: for odd `n = 2 m + 1`, `Inf_i[Maj_n]` lies between `√(2 / (π n))` and
`√(2 / (π n)) * (1 + 1 / n) = √(2 / (π n)) + √(2 / π) / (n √n)` (nonnegative `O(n^{-3/2})` error)
[O'Donnell, Exercise 2.22(c)][ODonnell2014]. -/
theorem influence_signVal_majority_mem_Icc (m : ℕ) (i : Fin (2 * m + 1)) :
    √(2 / (π * (2 * m + 1 : ℝ))) ≤
        influence i (fun x => signVal (majority (2 * m + 1) x)) ∧
      influence i (fun x => signVal (majority (2 * m + 1) x)) ≤
        √(2 / (π * (2 * m + 1 : ℝ))) * (1 + 1 / (2 * m + 1 : ℝ)) := by
  rw [influence_signVal_majority_eq_centralBinom]
  have hpi : 0 < π := pi_pos
  have hn : (0 : ℝ) < 2 * m + 1 := by positivity
  obtain ⟨hlo, hhi⟩ := two_div_pi_mul_centralBinom_div_mem_Icc m
  have hscale : (0 : ℝ) < 2 / (π * (2 * m + 1 : ℝ)) := by positivity
  have hsqrt : √(2 / π) / √(2 * m + 1 : ℝ) = √(2 / (π * (2 * m + 1 : ℝ))) := by
    conv_rhs => rw [div_mul_eq_div_div, sqrt_div (by positivity)]
  have h1 : 2 / π * √(2 / π) / ((2 * m + 1 : ℝ) * √(2 * m + 1 : ℝ)) =
      2 / (π * (2 * m + 1 : ℝ)) * √(2 / (π * (2 * m + 1 : ℝ))) := by
    rw [← hsqrt]; field_simp
  have h2 : 2 / π * ((Nat.centralBinom m : ℝ) / 4 ^ m / (2 * m + 1 : ℝ)) =
      2 / (π * (2 * m + 1 : ℝ)) * ((Nat.centralBinom m : ℝ) / 4 ^ m) := by field_simp
  rw [h1, h2] at hlo hhi
  exact ⟨le_of_mul_le_mul_left hlo hscale,
    le_of_mul_le_mul_left (by rwa [mul_assoc] at hhi) hscale⟩

/-- **Exercise 2.22(d)**: for odd `n = 2 m + 1`, `2 / π ≤ W^1[Maj_n] ≤ (2 / π) * (1 + 2 / n)`
[O'Donnell, Exercise 2.22(d)][ODonnell2014]. -/
theorem levelWeight_one_signVal_majority_mem_Icc (m : ℕ) :
    2 / π ≤ levelWeight 1 (fun x => signVal (majority (2 * m + 1) x)) ∧
      levelWeight 1 (fun x => signVal (majority (2 * m + 1) x)) ≤
        2 / π * (1 + 2 / (2 * m + 1 : ℝ)) := by
  refine ⟨by simpa using le_levelWeight_signVal_majority (m := m) (j := 0) (Nat.zero_le m), ?_⟩
  cases m with
  | zero =>
    have hW1 : levelWeight 1 (fun x => signVal (majority (2 * 0 + 1) x)) = 1 := by
      rw [levelWeight_one]
      simp [fourierCoeff_signVal_majority_singleton 0]
    rw [hW1]
    have hpi := pi_pos
    have hpi4 := pi_lt_four
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one]
    rw [show 2 / π * (1 + 2) = 6 / π by ring, le_div_iff₀ hpi]
    linarith
  | succ k =>
    have h := levelWeight_signVal_majority_le (m := k + 1) (j := 0) (by omega)
    simpa [mul_comm] using h

/-- **Exercise 2.22(e)**: for odd `n = 2 m + 1`,
`√(2 / π) √n ≤ I[Maj_n] ≤ √(2 / π) √n + √(2 / π) / √n`
[O'Donnell, Exercise 2.22(e)][ODonnell2014]. -/
theorem totalInfluence_signVal_majority_odd_mem_Icc (m : ℕ) :
    √(2 / π) * √(2 * m + 1 : ℝ) ≤
        totalInfluence (fun x => signVal (majority (2 * m + 1) x)) ∧
      totalInfluence (fun x => signVal (majority (2 * m + 1) x)) ≤
        √(2 / π) * √(2 * m + 1 : ℝ) + √(2 / π) / √(2 * m + 1 : ℝ) := by
  have hpi : 0 < π := pi_pos
  have hn : (0 : ℝ) < 2 * m + 1 := by positivity
  set I0 : ℝ := influence ⟨0, by omega⟩ (fun x => signVal (majority (2 * m + 1) x))
  obtain ⟨hlo, hhi⟩ := influence_signVal_majority_mem_Icc m ⟨0, by omega⟩
  have htot : totalInfluence (fun x => signVal (majority (2 * m + 1) x)) =
      (2 * m + 1 : ℝ) * I0 := by
    simp only [totalInfluence, I0, influence_signVal_majority_eq_centralBinom, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  have hsqrt : (2 * m + 1 : ℝ) * √(2 / (π * (2 * m + 1 : ℝ))) =
      √(2 / π) * √(2 * m + 1 : ℝ) := by
    rw [← div_div, sqrt_div (by positivity), mul_div_left_comm, div_sqrt, mul_comm]
  rw [htot]
  constructor
  · calc √(2 / π) * √(2 * m + 1 : ℝ)
        = (2 * m + 1 : ℝ) * √(2 / (π * (2 * m + 1 : ℝ))) := hsqrt.symm
      _ ≤ (2 * m + 1 : ℝ) * I0 := mul_le_mul_of_nonneg_left hlo hn.le
  · calc (2 * m + 1 : ℝ) * I0
        ≤ (2 * m + 1 : ℝ) * (√(2 / (π * (2 * m + 1 : ℝ))) * (1 + 1 / (2 * m + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hhi hn.le
      _ = √(2 / π) * √(2 * m + 1 : ℝ) * (1 + 1 / (2 * m + 1 : ℝ)) := by
          rw [← mul_assoc, hsqrt]
      _ = √(2 / π) * √(2 * m + 1 : ℝ) + √(2 / π) / √(2 * m + 1 : ℝ) := by
          have hsne : √(2 * m + 1 : ℝ) ≠ 0 := (sqrt_pos.2 hn).ne'
          have hsq : √(2 * m + 1 : ℝ) * √(2 * m + 1 : ℝ) = (2 * m + 1 : ℝ) := mul_self_sqrt hn.le
          field_simp
          nlinarith

/-! ### Even majority with arbitrary tie-breaking: Exercise 2.22(f) and Theorem 2.33 -/

private theorem card_pivotal_of_weight_eq_half {m : ℕ} {f : BooleanFunction (2 * (m + 1))}
    (hhi : ∀ x, m + 1 < weight x → f x = true) (hlo : ∀ x, weight x < m + 1 → f x = false)
    {x : BitString (2 * (m + 1))} (hx : weight x = m + 1) :
    #{i : Fin (2 * (m + 1)) | f (update x i (!x i)) ≠ f x} = m + 1 := by
  have hflip (i : Fin (2 * (m + 1))) : f (update x i (!x i)) = !x i := by
    cases hxi : x i with
    | false =>
      have hw : weight (update x i true) = m + 2 := by
        rw [weight_update_true hxi, hx]
      simpa using hhi (update x i true) (by omega)
    | true =>
      have hw : weight (update x i false) = m := by
        have := weight_update_false hxi
        omega
      simpa using hlo (update x i false) (by omega)
  have hset : (univ.filter fun i : Fin (2 * (m + 1)) => f (update x i (!x i)) ≠ f x) =
      univ.filter fun i : Fin (2 * (m + 1)) => x i = f x := by
    ext i
    simp only [mem_filter, mem_univ, true_and, hflip i]
    cases x i <;> cases f x <;> decide
  rw [hset]
  cases f x with
  | true => simpa [weight] using hx
  | false =>
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * (m + 1)))))
      (fun i => x i = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hsplit
    change weight x + #{i | x i = false} = 2 * (m + 1) at hsplit
    omega

/-- **Exercise 2.22(f) (exact identity)**: for even `n = 2 (m + 1)`, every majority function `f`
(with arbitrary tie-breaking on balanced inputs of weight `m + 1`) has the exact same total
influence as `Maj_{2 m + 1}` [O'Donnell, Exercise 2.22(f)][ODonnell2014]. -/
theorem totalInfluence_eq_majority_of_even_majority {m : ℕ} {f : BooleanFunction (2 * (m + 1))}
    (hhi : ∀ x, m + 1 < weight x → f x = true) (hlo : ∀ x, weight x < m + 1 → f x = false) :
    totalInfluence (fun x => signVal (f x)) =
      totalInfluence (fun x => signVal (majority (2 * m + 1) x)) := by
  let S : Finset (BitString (2 * (m + 1)) × Fin (2 * (m + 1))) :=
    univ.filter fun p => f (update p.1 p.2 (!p.1 p.2)) ≠ f p.1
  let A := S.filter fun p => weight p.1 = m + 1
  let B := S.filter fun p => weight p.1 ≠ m + 1
  have hwf (x : BitString (2 * (m + 1))) (i : Fin (2 * (m + 1))) :
      weight (update x i (!x i)) = weight x + 1 ∨ weight x = weight (update x i (!x i)) + 1 := by
    cases hxi : x i with
    | false => exact Or.inl (by simpa using weight_update_true hxi)
    | true =>
      have hw1 : 1 ≤ weight x := card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hxi⟩⟩
      have := weight_update_false hxi
      exact Or.inr (by simpa [hxi] using (by omega : weight x = weight (update x i false) + 1))
  have hAB : #B = #A := by
    refine Finset.card_bij (fun p _ => (update p.1 p.2 (!p.1 p.2), p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [B, A, S, mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨by simpa [update_idem] using hp.1.symm, by_contra fun hne => hp.1 ?_⟩
      rcases lt_or_gt_of_ne hp.2 with hlt | hgt
      · rw [hlo p.1 hlt, hlo _ (by rcases hwf p.1 p.2 with hw | hw <;> omega)]
      · rw [hhi p.1 hgt, hhi _ (by rcases hwf p.1 p.2 with hw | hw <;> omega)]
    · rintro ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨hx, rfl⟩
      exact Prod.ext (by simpa [update_idem] using congrArg (fun y => update y i₁ (!y i₁)) hx) rfl
    · intro q hq
      refine ⟨(update q.1 q.2 (!q.1 q.2), q.2), ?_, by simp [update_idem]⟩
      simp only [A, B, S, mem_filter, mem_univ, true_and] at hq ⊢
      exact ⟨by simpa [update_idem] using hq.1.symm, by rcases hwf q.1 q.2 with hw | hw <;> omega⟩
  have hS_eq : #S = 2 * #A := by
    have hsplit := card_filter_add_card_filter_not (s := S) (fun p => weight p.1 = m + 1)
    change #A + #B = #S at hsplit
    omega
  have hA_card : #A = (2 * (m + 1)).choose (m + 1) * (m + 1) := by
    have hpart : #A = ∑ x with weight x = m + 1,
        #{i : Fin (2 * (m + 1)) | f (update x i (!x i)) ≠ f x} := by
      simp only [A, S, filter_filter, card_filter, Fintype.sum_prod_type, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with hx <;> simp [hx]
    rw [hpart,
      sum_congr rfl (fun x hx => card_pivotal_of_weight_eq_half hhi hlo (mem_filter.1 hx).2),
      sum_const, smul_eq_mul, card_filter_weight_eq, Fintype.card_fin]
  have hS_sum : ∑ x : BitString (2 * (m + 1)),
      (#{i : Fin (2 * (m + 1)) | f (update x i (!x i)) ≠ f x} : ℝ) = (#S : ℝ) := by
    exact_mod_cast (by simp [S, card_filter, Fintype.sum_prod_type] :
      #S = ∑ x : BitString (2 * (m + 1)), #{i | f (update x i (!x i)) ≠ f x}).symm
  rw [totalInfluence_signVal, Fintype.expect_eq_sum_div_card, hS_sum, hS_eq, hA_card,
    totalInfluence_majority_eq_card_mul_centralBinom, show (2 * m + 1) / 2 = m by omega,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : (2 : ℝ) ^ (2 * (m + 1)) = 4 ^ (m + 1) := by rw [pow_mul]; norm_num
  have hsucc := centralBinom_div_four_pow_succ m
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hsucc
  push_cast
  rw [hpow, show (2 : ℝ) * (((2 * (m + 1)).choose (m + 1) : ℝ) * (m + 1)) / 4 ^ (m + 1) =
      (2 * (m : ℝ) + 2) * (((2 * (m + 1)).choose (m + 1) : ℝ) / 4 ^ (m + 1)) by ring, hsucc]
  field_simp

/-- **Exercise 2.22(f) (asymptotic error bound)**: for even `n = 2 (m + 1)` and any majority
function `f` on `n` bits (arbitrary tie-breaking), `|I[f] - √(2 / π) √n| ≤ 2 √(2 / π) / √n`
[O'Donnell, Exercise 2.22(f)][ODonnell2014]. -/
theorem abs_totalInfluence_sub_sqrt_le_of_even_majority {m : ℕ}
    {f : BooleanFunction (2 * (m + 1))}
    (hhi : ∀ x, m + 1 < weight x → f x = true) (hlo : ∀ x, weight x < m + 1 → f x = false) :
    |totalInfluence (fun x => signVal (f x)) - √(2 / π) * √((2 * (m + 1) : ℕ) : ℝ)| ≤
      2 * √(2 / π) / √((2 * (m + 1) : ℕ) : ℝ) := by
  rw [totalInfluence_eq_majority_of_even_majority hhi hlo]
  obtain ⟨hloM, hhiM⟩ := totalInfluence_signVal_majority_odd_mem_Icc m
  set a : ℝ := 2 * (m : ℝ) + 1
  set b : ℝ := ((2 * (m + 1) : ℕ) : ℝ)
  have hb_eq : b = a + 1 := by dsimp [a, b]; push_cast; ring
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hba : b ≤ 2 * a := by linarith
  have hc : 0 ≤ √(2 / π) := by positivity
  have hsqrt_le : √a ≤ √b := sqrt_le_sqrt (by linarith)
  have hinv_le : 1 / √a ≤ 2 / √b := by
    rw [div_le_div_iff₀ (sqrt_pos.2 ha0) (sqrt_pos.2 hb0)]
    have hsq : √b ^ 2 ≤ (2 * √a) ^ 2 := by
      rw [sq_sqrt hb0.le, mul_pow, sq_sqrt ha0.le]
      linarith
    linarith [le_of_sq_le_sq hsq (by positivity)]
  have hdiff_sqrt : √b - √a ≤ 1 / √b := by
    have hprod : (√b - √a) * (√b + √a) = 1 := by
      have : (√b - √a) * (√b + √a) = √b ^ 2 - √a ^ 2 := by ring
      rw [this, sq_sqrt hb0.le, sq_sqrt ha0.le, hb_eq]
      ring
    have hsum : √b ≤ √b + √a := by linarith [sqrt_nonneg a]
    rw [le_div_iff₀ (sqrt_pos.2 hb0)]
    have hge : 0 ≤ √b - √a := sub_nonneg.2 hsqrt_le
    nlinarith
  rw [abs_le]
  constructor
  · have h1 : √(2 / π) * (√b - √a) ≤ √(2 / π) / √b := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hdiff_sqrt) hc
    have h2 : 0 ≤ √(2 / π) / √b := by positivity
    have h3 : 2 * √(2 / π) / √b = 2 * (√(2 / π) / √b) := by ring
    linarith
  · have h1 : √(2 / π) / √a ≤ 2 * √(2 / π) / √b := by
      rw [show √(2 / π) / √a = √(2 / π) * (1 / √a) by ring,
        show 2 * √(2 / π) / √b = √(2 / π) * (2 / √b) by ring]
      exact mul_le_mul_of_nonneg_left hinv_le hc
    have h2 : √(2 / π) * √a ≤ √(2 / π) * √b := mul_le_mul_of_nonneg_left hsqrt_le hc
    linarith

/-- **Theorem 2.33 (explicit `O(n^{-1/2})` error bound for all `n ≥ 1`)**
[O'Donnell, Theorem 2.33][ODonnell2014]:
`|I[Maj_n] - √(2 / π) √n| ≤ 2 √(2 / π) / √n` for every `n ≥ 1`. -/
theorem abs_totalInfluence_majority_sub_sqrt_le {n : ℕ} (hn : 1 ≤ n) :
    |totalInfluence (fun x : BitString n => signVal (majority n x)) - √(2 / π) * √(n : ℝ)| ≤
      2 * √(2 / π) / √(n : ℝ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => omega
    | succ m =>
      exact abs_totalInfluence_sub_sqrt_le_of_even_majority
        (fun x hx => majority_eq_true_iff.2 (by omega))
        (fun x hx => by rw [← Bool.not_eq_true, majority_eq_true_iff]; omega)
  · obtain ⟨hlo, hhi⟩ := totalInfluence_signVal_majority_odd_mem_Icc k
    have hnonneg : 0 ≤ √(2 / π) / √(2 * k + 1 : ℝ) := by positivity
    have h2 : 2 * √(2 / π) / √(2 * k + 1 : ℝ) = 2 * (√(2 / π) / √(2 * k + 1 : ℝ)) := by ring
    have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; rfl
    rw [hcast, abs_le]
    constructor <;> linarith

/-- **Theorem 2.33 (`IsBigO` form)**: `I[Maj_n] = √(2 / π) √n + O(1 / √n)`
[O'Donnell, Theorem 2.33][ODonnell2014]. -/
theorem totalInfluence_majority_sub_isBigO :
    (fun n : ℕ =>
        totalInfluence (fun x : BitString n => signVal (majority n x)) - √(2 / π) * √(n : ℝ))
      =O[atTop] fun n : ℕ => 1 / √(n : ℝ) := by
  refine IsBigO.of_bound (2 * √(2 / π)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (sqrt_pos.2 hpos)),
    mul_one_div]
  exact abs_totalInfluence_majority_sub_sqrt_le hn

/-! ### Quantitative `O(1/n)` rate in Proposition 2.58: Exercise 2.24 -/

/-- **Exercise 2.24 (degree-1 coefficient bound)**: if all degree-1 Fourier coefficients of a
Boolean function `f` on `n` bits are equal, then
`|f̂({i})| ≤ √(2 / (π n)) * (1 + 1 / n)` [O'Donnell, Exercise 2.24][ODonnell2014]. -/
theorem abs_fourierCoeff_singleton_le_of_fourierCoeff_singleton_eq {n : ℕ}
    (f : BooleanFunction n)
    (heq : ∀ i j : Fin n,
      fourierCoeff (fun x => signVal (f x)) {i} = fourierCoeff (fun x => signVal (f x)) {j})
    (i : Fin n) :
    |fourierCoeff (fun x => signVal (f x)) {i}| ≤
      √(2 / (π * n)) * (1 + (n : ℝ)⁻¹) := by
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt i.pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hW := card_mul_levelWeight_one_le_of_fourierCoeff_singleton_eq f heq
  have hW_eq : levelWeight 1 (fun x => signVal (f x)) =
      (n : ℝ) * fourierCoeff (fun x => signVal (f x)) {i} ^ 2 := by
    rw [levelWeight_one]
    simp only [heq _ i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmaj : (𝔼 x : BitString n, |∑ j : Fin n, signVal (x j)|) ≤
      √(2 / π) * √(n : ℝ) * (1 + (n : ℝ)⁻¹) := by
    rw [← totalInfluence_majority_eq_expect_abs]
    simpa [Fintype.card_fin] using
      (monotone_majority (n := n)).isUnate.totalInfluence_le_sqrt_two_div_pi_mul
        (by simpa [Fintype.card_fin] using hn1)
  have hsq : ((n : ℝ) * |fourierCoeff (fun x => signVal (f x)) {i}|) ^ 2 ≤
      (√(2 / π) * √(n : ℝ) * (1 + (n : ℝ)⁻¹)) ^ 2 := by
    calc ((n : ℝ) * |fourierCoeff (fun x => signVal (f x)) {i}|) ^ 2
        = (n : ℝ) * levelWeight 1 (fun x => signVal (f x)) := by
          rw [hW_eq, mul_pow, sq_abs]; ring
      _ ≤ (𝔼 x : BitString n, |∑ j : Fin n, signVal (x j)|) ^ 2 := hW
      _ ≤ (√(2 / π) * √(n : ℝ) * (1 + (n : ℝ)⁻¹)) ^ 2 := by gcongr
  have hlin := le_of_sq_le_sq hsq (by positivity)
  have hdiv : √(2 / π) * √(n : ℝ) / n = √(2 / (π * n)) := by
    conv_rhs => rw [div_mul_eq_div_div, sqrt_div (by positivity)]
    rw [mul_div_assoc, sqrt_div_self, ← div_eq_mul_inv]
  calc |fourierCoeff (fun x => signVal (f x)) {i}|
      ≤ (√(2 / π) * √(n : ℝ) * (1 + (n : ℝ)⁻¹)) / n :=
        (le_div_iff₀' hnpos).2 hlin
    _ = (√(2 / π) * √(n : ℝ) / n) * (1 + (n : ℝ)⁻¹) := by ring
    _ = √(2 / (π * n)) * (1 + (n : ℝ)⁻¹) := by rw [hdiv]

/-- **Exercise 2.24 (`O(1/n)` quantitative Proposition 2.58)**: every Boolean function `f` on
`n ≥ 1` bits whose degree-1 Fourier coefficients are all equal satisfies
`W^1[f] ≤ 2 / π + 6 / (π n)` [O'Donnell, Exercise 2.24][ODonnell2014]. -/
theorem levelWeight_one_le_two_div_pi_add_of_fourierCoeff_singleton_eq {n : ℕ} (hn : 1 ≤ n)
    (f : BooleanFunction n)
    (heq : ∀ i j : Fin n,
      fourierCoeff (fun x => signVal (f x)) {i} = fourierCoeff (fun x => signVal (f x)) {j}) :
    levelWeight 1 (fun x => signVal (f x)) ≤ 2 / π + 6 / (π * n) := by
  have hpi : 0 < π := pi_pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hcoeff := abs_fourierCoeff_singleton_le_of_fourierCoeff_singleton_eq f heq ⟨0, hn⟩
  have hstep : levelWeight 1 (fun x => signVal (f x)) ≤ 2 / π * (1 + (n : ℝ)⁻¹) ^ 2 := by
    rw [levelWeight_one]
    simp only [heq _ ⟨0, hn⟩, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← sq_abs]
    calc (n : ℝ) * |fourierCoeff (fun x => signVal (f x)) {⟨0, hn⟩}| ^ 2
        ≤ (n : ℝ) * (√(2 / (π * n)) * (1 + (n : ℝ)⁻¹)) ^ 2 := by gcongr
      _ = 2 / π * (1 + (n : ℝ)⁻¹) ^ 2 := by
          rw [mul_pow, sq_sqrt (by positivity)]
          field_simp
  refine hstep.trans ?_
  have hinv_sq : ((n : ℝ)⁻¹) ^ 2 ≤ (n : ℝ)⁻¹ := by
    have hle1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    nlinarith [inv_nonneg.2 hnpos.le]
  calc 2 / π * (1 + (n : ℝ)⁻¹) ^ 2
      = 2 / π + 2 / π * (2 * (n : ℝ)⁻¹ + ((n : ℝ)⁻¹) ^ 2) := by ring
    _ ≤ 2 / π + 2 / π * (3 * (n : ℝ)⁻¹) := by gcongr; linarith
    _ = 2 / π + 6 / (π * n) := by field_simp; ring

end Cslib.BitString
