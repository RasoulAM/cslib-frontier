/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.ConditionalExpectation
import CslibFrontier.Probability.Product.Resample

/-!
# Upper Efron-Stein variance tensorization for finite product distributions

For an independent finite product distribution `Cslib.Probability.PMF.pi μ` on `∀ i : ι, α i`
and any real-valued function `f : (∀ i, α i) → ℝ`, the variance of `f` under `pi μ` is bounded
above by the sum of the expected single-coordinate conditional variances
(`Cslib.Probability.PMF.variance_pi_le_sum_expect_variance`):
```
variance (pi μ) f ≤ ∑ i, expect (pi μ) fun x => variance (μ i) fun a => f (Function.update x i a).
```

This is the nonsymmetric Efron-Stein variance tensorization inequality
([Efron and Stein][EfronStein1981], [Steele][Steele1986]) for arbitrary finite product `PMF`s,
complementing the single-coordinate ANOVA lower bound
`Cslib.Probability.PMF.sum_variance_expect_update_le` in
`CslibFrontier.Probability.Product.EfronStein`.

The proof telescopes `variance (pi μ) (condExpect μ f S)` along `S : Finset ι` from `∅` to `univ`,
using the coordinate tower law `sum_mul_condExpect_insert` and Cauchy-Schwarz on the two-copy
variance representation `variance_eq_half_expect_sq_sub`.

## Main results

* `Cslib.Probability.PMF.variance_pi_le_sum_expect_variance`: upper Efron-Stein variance
  tensorization for arbitrary finite product PMFs.

## References

* [B. Efron, C. Stein, *The jackknife estimate of variance*][EfronStein1981]
* [J. M. Steele, *An Efron-Stein Inequality for Nonsymmetric Statistics*][Steele1986]
* Builds on discrete probability infrastructure in `CslibFrontier.Probability.*` authored by
  Christian Reitwiessner, Davide Paglieri, Edward Lockhart, Karn Seth, Renfei Zhou, and
  Samuel Schlesinger.
-/

public section

namespace Cslib.Probability.PMF

open Finset

private theorem bind_fixedPi_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (μ : ∀ i, PMF (α i)) (S : Finset ι) :
    (pi μ).bind (fixedPi μ S) = pi μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show fixedPi μ ∅ = fun _ => pi μ from funext (fixedPi_empty μ)]
    exact PMF.bind_const _ _
  | @insert i S hi ih =>
    have hstep : fixedPi μ (insert i S) = fun x =>
        (fixedPi μ S x).map fun y => Function.update y i (x i) := funext fun x => by
      rw [fixedPi, fixedPi, ← pi_update_pure]
      refine congrArg pi (funext fun j => ?_)
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji]
    rw [hstep, ← pi_bind_update μ i, PMF.bind_bind]
    refine congrArg (μ i).bind (funext fun a => ?_)
    have hcongr (x : ∀ j, α j) : fixedPi μ S (Function.update x i a) = fixedPi μ S x :=
      fixedPi_congr μ S fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) a x
    simp_rw [pi_update_pure, PMF.bind_map, Function.comp_def, Function.update_self, hcongr]
    rw [← PMF.map_bind, ih]

private theorem fixedPi_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (μ : ∀ i, PMF (α i)) (S : Finset ι) {i : ι} (hi : i ∈ S)
    (x : ∀ j, α j) (a : α i) :
    fixedPi μ S (Function.update x i a) = (fixedPi μ S x).map fun y => Function.update y i a := by
  rw [fixedPi, fixedPi, ← pi_update_pure]
  exact congrArg pi (funext fun j => by
    by_cases hji : j = i
    · subst hji
      simp [hi]
    · simp [hji])

private theorem variance_condExpect_insert_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, PMF (α i)) (f : (∀ i, α i) → ℝ)
    {S : Finset ι} {i : ι} (hi : i ∉ S) :
    variance (pi μ) (condExpect μ f (insert i S)) - variance (pi μ) (condExpect μ f S) ≤
      expect (pi μ) fun x => variance (μ i) fun a => f (Function.update x i a) := by
  classical
  let g := condExpect μ f (insert i S)
  have hmean (T : Finset ι) : expect (pi μ) (condExpect μ f T) = expect (pi μ) f := by
    simpa only [expect, sum_bind_mul, condExpect] using
      congrArg (fun p : PMF (∀ j, α j) => expect p f) (bind_fixedPi_eq_pi μ T)
  have hdiff : variance (pi μ) g - variance (pi μ) (condExpect μ f S) =
      expect (pi μ) fun x => variance (μ i) fun a => g (Function.update x i a) := by
    rw [variance_eq_expect_sq_sub_sq, variance_eq_expect_sq_sub_sq, hmean, hmean,
      sub_sub_sub_cancel_right]
    simp only [expect, variance_eq_expect_sq_sub_sq,
      show ∀ x, ∑ a, (μ i a).toReal * g (Function.update x i a) = condExpect μ f S x from
        sum_mul_condExpect_insert μ f hi, mul_sub, Finset.sum_sub_distrib]
    linarith [sum_pi_mul_update μ i fun x => g x ^ 2]
  have hvar_le (x : ∀ j, α j) :
      variance (μ i) (fun a => g (Function.update x i a)) ≤
        expect (fixedPi μ (insert i S) x)
          fun y => variance (μ i) fun a => f (Function.update y i a) := by
    simp only [variance_eq_half_expect_sq_sub, expect, sum_bind_mul, sum_map_mul, Finset.sum_div,
      mul_div_assoc, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      enter [2, a]
      rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hsq : (g (Function.update x i a) - g (Function.update x i b)) ^ 2 ≤
        ∑ y, (fixedPi μ (insert i S) x y).toReal *
          (f (Function.update y i a) - f (Function.update y i b)) ^ 2 := by
      rw [show g (Function.update x i a) - g (Function.update x i b) =
          ∑ y, (fixedPi μ (insert i S) x y).toReal *
            (f (Function.update y i a) - f (Function.update y i b)) by
        simp only [g, condExpect, fixedPi_update_eq μ (insert i S) (Finset.mem_insert_self i S),
          sum_map_mul, mul_sub, Finset.sum_sub_distrib]]
      simpa only [sum_toReal, one_mul] using
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
          (f := fun y => (fixedPi μ (insert i S) x y).toReal)
          (g := fun y => (fixedPi μ (insert i S) x y).toReal *
            (f (Function.update y i a) - f (Function.update y i b)) ^ 2)
          (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => by positivity)
          fun _ _ => le_of_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ (μ i a).toReal * ((μ i b).toReal / 2))
    rw [Finset.mul_sum] at hmul
    exact (le_of_eq (by ring)).trans (hmul.trans_eq (Finset.sum_congr rfl fun _ _ => by ring))
  rw [hdiff]
  refine (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hvar_le x) ENNReal.toReal_nonneg).trans_eq ?_
  simpa only [expect, sum_bind_mul] using
    congrArg (fun p : PMF (∀ j, α j) => expect p fun y =>
      variance (μ i) fun a => f (Function.update y i a)) (bind_fixedPi_eq_pi μ (insert i S))

/-- **Upper Efron-Stein variance tensorization** for finite product PMFs: the variance of any
real-valued function of independent coordinates is at most the sum of expected single-coordinate
conditional variances ([EfronStein1981], [Steele1986]). -/
theorem variance_pi_le_sum_expect_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, PMF (α i)) (f : (∀ i, α i) → ℝ) :
    variance (pi μ) f ≤
      ∑ i : ι, expect (pi μ) fun x => variance (μ i) fun a => f (Function.update x i a) := by
  have hind (S : Finset ι) :
      variance (pi μ) (condExpect μ f S) ≤
        ∑ i ∈ S, expect (pi μ) fun x => variance (μ i) fun a => f (Function.update x i a) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [show condExpect μ f ∅ = fun _ => ∑ y, (pi μ y).toReal * f y from
        funext (condExpect_empty μ f)]
      simp [variance, expect_const]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      linarith [variance_condExpect_insert_le μ f hi]
  simpa only [show condExpect μ f Finset.univ = f from funext (condExpect_univ μ f)] using
    hind Finset.univ

end Cslib.Probability.PMF
