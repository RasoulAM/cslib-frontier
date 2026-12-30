/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counting polynomial threshold functions via Chow's theorem

By Chow's theorem (`BitString.IsPTFOn.eq_of_fourierCoeff_eq`), every polynomial threshold function
`f : (ι → Bool) → Bool` over a Fourier support family `T : Finset (Finset ι)` is uniquely determined
by its Fourier coefficients `f̂(S)` for `S ∈ T`. Because each `∑ x, signVal (f x) * chi ℝ S x` is
determined by the count `#{x | signVal (f x) * chi ℝ S x = 1} ∈ {0, …, 2 ^ n}`, there are at most
`(2 ^ n + 1) ^ #T` threshold functions over `T` (`BitString.card_isPTFOn_le`), and at most
`(2 ^ n + 1) ^ (∑ j ≤ k, C(n, j))` degree-`k` PTFs (`BitString.card_isPTF_le_pow_sum_choose`).

Since `M = ∑ j ≤ k, C(n, j)` satisfies both `M ≤ 2 ^ n` (giving `(1 + 2 ^ (-n)) ^ M ≤ e < 4`) and
`n * M ≤ n ^ (k + 1) + n`, this yields the explicit bound
`#{f | IsPTF k f} ≤ 2 ^ (n ^ (k + 1) + n + 2)` for every finite `ι` and every `k : ℕ`
(`BitString.card_isPTF_le`), covering linear threshold functions (`k = 1`, `2 ^ (n ^ 2 + O(n))`)
and degree-`k` PTFs (`2 ^ (n ^ (k + 1) + O(n))`) [O'Donnell, Exercise 5.4(a)–(b)][ODonnell2014].

Downstream in the circuit library, `Cslib.Circuits.Boolean.WeightedThreshold.card_isLTF_le` proves
the `k = 1` `(2 ^ n + 1) ^ (n + 1)` bound for the weak-threshold `IsLTF` predicate; this module
works in `Foundations/` over Fourier `IsPTFOn` and `IsPTF k` for every degree `k`.

## Main results

* `Cslib.BitString.card_isPTFOn_le`: at most `(2 ^ |ι| + 1) ^ #T` Boolean functions satisfy
  `IsPTFOn T`.
* `Cslib.BitString.card_isPTF_le_pow_sum_choose`: at most `(2 ^ |ι| + 1) ^ (∑ j ≤ k, C(|ι|, j))`
  Boolean functions satisfy `IsPTF k`.
* `Cslib.BitString.card_isPTF_le`: Exercise 5.4(a)–(b), at most
  `2 ^ (|ι| ^ (k + 1) + |ι| + 2)` Boolean functions satisfy `IsPTF k`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §5.6, Exercise 5.4, p. 134.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Chow counting bound for `IsPTFOn`**: at most `(2 ^ |ι| + 1) ^ #T` Boolean functions on
`ι → Bool` are polynomial threshold functions supported on `T`. -/
theorem card_isPTFOn_le (T : Finset (Finset ι)) :
    open Classical in
    #{f : (ι → Bool) → Bool | IsPTFOn T f} ≤ (2 ^ Fintype.card ι + 1) ^ #T := by
  classical
  have hcard_cube : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_bool]
  let chow : ((ι → Bool) → Bool) → T → Fin (2 ^ Fintype.card ι + 1) :=
    fun f S => ⟨#{x : ι → Bool | signVal (f x) * chi ℝ S.val x = 1},
      Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by rw [card_univ, hcard_cube]))⟩
  have hfc (f : (ι → Bool) → Bool) (S : Finset ι) :
      fourierCoeff (fun x => signVal (f x)) S =
        (2 * (#{x : ι → Bool | signVal (f x) * chi ℝ S x = 1} : ℝ) -
          (2 ^ Fintype.card ι : ℝ)) / (2 ^ Fintype.card ι : ℝ) := by
    rw [fourierCoeff, expect_eq_sum_div_card, card_univ, hcard_cube, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    have hsplit : ∑ x : ι → Bool, signVal (f x) * chi ℝ S x =
        ∑ x : ι → Bool, (2 * (if signVal (f x) * chi ℝ S x = 1 then (1 : ℝ) else 0) - 1) := by
      refine sum_congr rfl fun x _ => ?_
      have hsq : (signVal (f x) * chi ℝ S x) ^ 2 = 1 := by
        rw [mul_pow, sq, signVal_mul_self, sq, chi_mul_self, one_mul]
      rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> norm_num [h1]
    rw [hsplit, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, hcard_cube,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hinj : Set.InjOn chow (univ.filter fun f : (ι → Bool) → Bool => IsPTFOn T f) := by
    intro f hf g hg hfg
    refine (mem_filter.mp hg).2.eq_of_fourierCoeff_eq fun S hS => ?_
    have hval : #{x : ι → Bool | signVal (f x) * chi ℝ S x = 1} =
        #{x : ι → Bool | signVal (g x) * chi ℝ S x = 1} :=
      congrArg Fin.val (congrFun hfg ⟨S, hS⟩)
    rw [hfc f S, hfc g S, hval]
  calc #{f : (ι → Bool) → Bool | IsPTFOn T f}
      ≤ Fintype.card (T → Fin (2 ^ Fintype.card ι + 1)) := by
        simpa only [card_univ] using Finset.card_le_card_of_injOn chow (fun _ _ => mem_univ _) hinj
    _ = (2 ^ Fintype.card ι + 1) ^ #T := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- **Binomial Chow counting bound for `IsPTF k`**: on `n = |ι|` bits, at most
`(2 ^ n + 1) ^ (∑ j ≤ k, C(n, j))` Boolean functions are degree-`k` polynomial threshold
functions. -/
theorem card_isPTF_le_pow_sum_choose (k : ℕ) :
    open Classical in
    #{f : (ι → Bool) → Bool | IsPTF k f} ≤
      (2 ^ Fintype.card ι + 1) ^ (∑ j ∈ range (k + 1), (Fintype.card ι).choose j) := by
  classical
  rw [← Finset.card_filter_card_le_eq_sum_choose (α := ι) k]
  convert card_isPTFOn_le (univ.filter fun S : Finset ι => #S ≤ k) using 2
  exact Finset.filter_congr fun _ _ => Iff.rfl

/-- **Upper bound on the number of LTFs and degree-`k` PTFs**
[O'Donnell, Exercise 5.4(a)–(b)][ODonnell2014]: on `n = |ι|` bits, at most
`2 ^ (n ^ (k + 1) + n + 2)` Boolean functions are degree-`k` polynomial threshold functions.
At `k = 1` this gives `2 ^ (n ^ 2 + n + 2)` for linear threshold functions (part (a)), and for
general `k` it gives `2 ^ (n ^ (k + 1) + O(n))` (part (b)). -/
theorem card_isPTF_le (k : ℕ) :
    open Classical in
    #{f : (ι → Bool) → Bool | IsPTF k f} ≤
      2 ^ (Fintype.card ι ^ (k + 1) + Fintype.card ι + 2) := by
  classical
  set n := Fintype.card ι
  set M := ∑ j ∈ range (k + 1), n.choose j
  have hM_le_pow : M ≤ 2 ^ n := by
    rw [show M = #{S : Finset ι | #S ≤ k} from (Finset.card_filter_card_le_eq_sum_choose k).symm]
    exact (card_le_univ _).trans_eq Fintype.card_finset
  have hpow_le : (2 ^ n + 1) ^ M ≤ 2 ^ (n * M + 2) := by
    have hreal : (((2 ^ n + 1) ^ M : ℕ) : ℝ) ≤ ((2 ^ (n * M + 2) : ℕ) : ℝ) := by
      push_cast
      have hfactor : ((2 : ℝ) ^ n + 1) ^ M = (2 : ℝ) ^ (n * M) * (1 + 1 / (2 : ℝ) ^ n) ^ M := by
        rw [pow_mul, ← mul_pow, mul_add, mul_one, mul_one_div_cancel (by positivity)]
      have hexp : (1 + 1 / (2 : ℝ) ^ n) ^ M ≤ Real.exp 1 := by
        calc (1 + 1 / (2 : ℝ) ^ n) ^ M
            ≤ (Real.exp (1 / (2 : ℝ) ^ n)) ^ M :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (1 / (2 : ℝ) ^ n)]) _
          _ = Real.exp ((M : ℝ) / (2 : ℝ) ^ n) := by
              rw [← Real.exp_natCast_mul, mul_one_div]
          _ ≤ Real.exp 1 := by
              refine Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr ?_)
              exact_mod_cast hM_le_pow
      rw [hfactor, pow_add]
      exact mul_le_mul_of_nonneg_left
        (hexp.trans (by linarith [Real.exp_one_lt_d9])) (by positivity)
    exact_mod_cast hreal
  have hM_poly : n * M ≤ n ^ (k + 1) + n := by
    by_cases hn2 : 2 ≤ n
    · rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · simp [M, hk0]
      · have hM_le : ∀ r ≥ 1, ∑ j ∈ range (r + 1), n.choose j ≤ n ^ r + 1 := by
          intro r hr
          induction r, hr using Nat.le_induction with
          | base =>
            rw [sum_range_succ, sum_range_succ, sum_range_zero]
            simp [add_comm]
          | succ r hr ih =>
            rw [sum_range_succ]
            have hdesc : n.choose (r + 1) * (r + 1).factorial ≤ n ^ (r + 1) := by
              rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.descFactorial_le_pow n (r + 1)
            have hch : 2 * n.choose (r + 1) ≤ n ^ (r + 1) := by
              have hfac : 2 ≤ (r + 1).factorial := by
                simpa using Nat.factorial_le (show 2 ≤ r + 1 by omega)
              nlinarith [Nat.mul_le_mul_left (n.choose (r + 1)) hfac]
            have hpow2 : 2 * n ^ r ≤ n ^ (r + 1) := by
              rw [pow_succ']
              exact Nat.mul_le_mul_right _ hn2
            omega
        calc n * M ≤ n * (n ^ k + 1) := Nat.mul_le_mul_left n (hM_le k hk_pos)
          _ = n ^ (k + 1) + n := by rw [mul_add, mul_one, pow_succ']
    · rcases (by omega : n = 0 ∨ n = 1) with hn0 | hn1
      · simp [hn0]
      · simpa only [hn1, one_mul, one_pow, pow_one] using hM_le_pow
  exact (card_isPTF_le_pow_sum_choose k).trans
    (hpow_le.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))

end Cslib.BitString
