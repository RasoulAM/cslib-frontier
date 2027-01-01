/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariance and conditional variance for finite discrete distributions

Defines covariance `Cslib.Probability.PMF.cov`, conditional expectation given an observable
`Cslib.Probability.PMF.condExpectOn` (disambiguated from the product-space
`Cslib.Probability.PMF.condExpect`), and expected conditional variance
`Cslib.Probability.PMF.expectedCondVar` for finite `PMF`s, and proves the pushforward and indicator
variance identities, the tower law, the law of total variance, coarsening monotonicity, and the
exact Boolean conditional-variance identity.

## Main definitions

* `Cslib.Probability.PMF.cov`: covariance of two real-valued observables under a finite `PMF`.
* `Cslib.Probability.PMF.condExpectOn`: conditional expectation `E[X | Y = y]` given an observable.
* `Cslib.Probability.PMF.expectedCondVar`: expected conditional variance `E_Y[Var(X | Y)]`.

## Main results

* `Cslib.Probability.PMF.variance_map`, `Cslib.Probability.PMF.variance_ind`: pushforward and
  point-indicator variance identities.
* `Cslib.Probability.PMF.cov_eq_expect_mul_sub`: `Cov(X, Y) = E[X Y] - E[X] E[Y]`.
* `Cslib.Probability.PMF.expect_condExpectOn`: tower law `E_Y[E[X | Y]] = E[X]`.
* `Cslib.Probability.PMF.variance_sub_expectedCondVar`: law of total variance
  `Var(X) - E_Y[Var(X | Y)] = Var_Y(E[X | Y])` [BarakRaghavendraSteurer2011, Lemma C.1, p. 30].
* `Cslib.Probability.PMF.expectedCondVar_le_comp`: coarsening monotonicity
  `E_Y[Var(X | Y)] ≤ E_{g(Y)}[Var(X | g(Y))]` [BarakRaghavendraSteurer2011, Lemma C.1, p. 30].
* `Cslib.Probability.PMF.expectedCondVar_bool`: Boolean conditional-variance formula
  `E_Y[Var(X | Y)] = Var(X) - Cov(X, 1_Y)² / Var(1_Y)`
  [BarakRaghavendraSteurer2011, Lemma C.2, p. 30].

## References

* [B. Barak, P. Raghavendra, D. Steurer, *Rounding Semidefinite Programming Hierarchies via Global
  Correlation*][BarakRaghavendraSteurer2011], Appendix C (Lemmas C.1--C.2, p. 30).

Built atop `CslibFrontier` foundations by Samuel Schlesinger (`Probability.Conditioning`,
`Probability.PMF.{Expect, Variance}`), Karn Seth and Davide Paglieri (`Probability.PMF.Variance`),
Edward Lockhart (`Probability.PMF.Variance`), Renfei Zhou (`Probability.PMF.Expect`), Christian
Reitwiessner (`Probability.Conditioning`, `Probability.PMF.Expect`), Phillipp Schoppmann
(`Probability.PMF.Expect`), and Vincent Liew (`Probability.PMF.{Expect, Variance}`).
-/

public section

namespace Cslib.Probability.PMF

open Finset
open scoped BigOperators

variable {Ω β γ : Type*} [Fintype Ω]

/-- Variance under a pushforward distribution equals variance of the composed observable. -/
theorem variance_map [Fintype β] (p : PMF Ω) (f : Ω → β) (g : β → ℝ) :
    variance (p.map f) g = variance p (g ∘ f) := by
  simp only [variance_eq_expect_sq_sub_sq, expect, sum_map_mul, Function.comp_apply]

/-- Variance of a point indicator `1_{· = a}` equals `p(a) (1 - p(a))`. -/
theorem variance_ind [DecidableEq Ω] (p : PMF Ω) (a : Ω) :
    variance p (fun x => if x = a then 1 else 0) = (p a).toReal * (1 - (p a).toReal) := by
  have he : expect p (fun x => if x = a then (1 : ℝ) else 0) = (p a).toReal := by
    rw [expect, sum_eq_single a (fun _ _ hx => by simp [hx]) (by simp)]; simp
  rw [variance_eq_expect_sq_sub_sq, he,
    show expect p (fun x => (if x = a then (1 : ℝ) else 0) ^ 2) = (p a).toReal from
      he ▸ sum_congr rfl fun _ _ => by dsimp only; split_ifs <;> simp]
  ring

/-- Covariance of two real-valued random variables under a finite `PMF`. -/
noncomputable def cov (p : PMF Ω) (X Y : Ω → ℝ) : ℝ :=
  expect p fun ω => (X ω - expect p X) * (Y ω - expect p Y)

/-- Defining equation for `cov`. -/
theorem cov_def (p : PMF Ω) (X Y : Ω → ℝ) :
    cov p X Y = expect p fun ω => (X ω - expect p X) * (Y ω - expect p Y) := by rfl

/-- Product-minus-mean formula for covariance: `Cov(X, Y) = E[X Y] - E[X] E[Y]`. -/
theorem cov_eq_expect_mul_sub (p : PMF Ω) (X Y : Ω → ℝ) :
    cov p X Y = expect p (fun ω => X ω * Y ω) - expect p X * expect p Y := by
  rw [cov, expect]
  simp only [show ∀ ω, (p ω).toReal * ((X ω - expect p X) * (Y ω - expect p Y)) =
      (p ω).toReal * (X ω * Y ω) - expect p Y * ((p ω).toReal * X ω) -
        expect p X * ((p ω).toReal * Y ω) + (p ω).toReal * (expect p X * expect p Y)
      from fun _ => by ring,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_toReal, one_mul]
  change expect p (fun ω => X ω * Y ω) - expect p Y * expect p X -
      expect p X * expect p Y + expect p X * expect p Y = _
  ring

/-- Conditional expectation `E[X | Y = y]` of `X` given an observable `Y` under `p : PMF Ω`. -/
noncomputable def condExpectOn (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) (y : β) : ℝ :=
  expect (conditionalSnd (p.map fun ω => (Y ω, ω)) y) X

/-- Defining equation for `condExpectOn`. -/
theorem condExpectOn_def (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) (y : β) :
    condExpectOn p Y X y = expect (conditionalSnd (p.map fun ω => (Y ω, ω)) y) X := by rfl

variable [Fintype β]

/-- Expected conditional variance `E_Y[Var(X | Y)]` under `p : PMF Ω`. -/
noncomputable def expectedCondVar (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) : ℝ :=
  expect (p.map Y) fun y => variance (conditionalSnd (p.map fun ω => (Y ω, ω)) y) X

/-- Defining equation for `expectedCondVar`. -/
theorem expectedCondVar_def (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) :
    expectedCondVar p Y X =
      expect (p.map Y) fun y => variance (conditionalSnd (p.map fun ω => (Y ω, ω)) y) X := by rfl

/-- Law of total expectation for `condExpectOn`: `E_Y[E[X | Y]] = E[X]`. -/
theorem expect_condExpectOn (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) :
    expect (p.map Y) (condExpectOn p Y X) = expect p X := by
  rw [expect, sum_map_mul]
  exact sum_conditionalSnd_map p Y fun _ ω => X ω

/-- **BRS11 Lemma C.1 (Law of total variance)** [BarakRaghavendraSteurer2011, p. 30]:
`Var(X) - E_Y[Var(X | Y)] = Var_Y(E[X | Y])`. -/
theorem variance_sub_expectedCondVar (p : PMF Ω) (Y : Ω → β) (X : Ω → ℝ) :
    variance p X - expectedCondVar p Y X = variance (p.map Y) (condExpectOn p Y X) := by
  rw [show expectedCondVar p Y X = expect p (fun ω => X ω ^ 2) -
      expect (p.map Y) (fun y => condExpectOn p Y X y ^ 2) by
      simp only [expectedCondVar, variance_eq_expect_sq_sub_sq, expect_sub]
      exact congrArg (· - _) (expect_condExpectOn p Y fun ω => X ω ^ 2),
    variance_eq_expect_sq_sub_sq, variance_eq_expect_sq_sub_sq, expect_condExpectOn]
  ring

/-- **BRS11 Lemma C.1 (Conditioning coarsening monotonicity)**
[BarakRaghavendraSteurer2011, p. 30]: `E_Y[Var(X | Y)] ≤ E_{g(Y)}[Var(X | g(Y))]`. -/
theorem expectedCondVar_le_comp [Fintype γ] (p : PMF Ω) (Y : Ω → β) (g : β → γ) (X : Ω → ℝ) :
    expectedCondVar p Y X ≤ expectedCondVar p (g ∘ Y) X := by
  let f (y : β) := expect (conditionalSnd (p.map fun ω => (Y ω, ω)) y)
    fun ω => (X ω - condExpectOn p (g ∘ Y) X (g y)) ^ 2
  refine (sum_le_sum (g := fun y => ((p.map Y) y).toReal * f y) fun y _ =>
    mul_le_mul_of_nonneg_left (by
      simp only [f, expect_sub_sq, ← condExpectOn_def]
      linarith [sq_nonneg (condExpectOn p Y X y - condExpectOn p (g ∘ Y) X (g y))])
      ENNReal.toReal_nonneg).trans_eq ?_
  rw [sum_map_mul]
  simp only [f, expect]
  rw [sum_conditionalSnd_map p Y fun y ω => (X ω - condExpectOn p (g ∘ Y) X (g y)) ^ 2,
    expectedCondVar, expect, sum_map_mul]
  exact (sum_conditionalSnd_map p (g ∘ Y) fun z ω => (X ω - condExpectOn p (g ∘ Y) X z) ^ 2).symm

/-- **BRS11 Lemma C.2** [BarakRaghavendraSteurer2011, p. 30]: for a Boolean variable `Y`,
`E_Y[Var(X | Y)] = Var(X) - Cov(X, 1_Y)² / Var(1_Y)` (unconditional via Lean's `0 / 0 = 0`
convention when `Var(1_Y) = 0`). -/
theorem expectedCondVar_bool (p : PMF Ω) (Y : Ω → Bool) (X : Ω → ℝ) :
    expectedCondVar p Y X =
      variance p X -
        cov p X (fun ω => if Y ω then 1 else 0) ^ 2 /
          variance p (fun ω => if Y ω then 1 else 0) := by
  let indY : Ω → ℝ := fun ω => if Y ω then 1 else 0
  set q := ((p.map Y) true).toReal
  set μ := expect p X
  set μ₁ := condExpectOn p Y X true
  set μ₀ := condExpectOn p Y X false
  have hqf : ((p.map Y) false).toReal = 1 - q := by
    linarith [Fintype.sum_bool (fun b => ((p.map Y) b).toReal) ▸ sum_toReal (p.map Y)]
  have hindE : expect p indY = q := by
    have h := sum_map_mul p Y (fun b : Bool => if b then (1 : ℝ) else 0)
    rw [Fintype.sum_bool] at h
    simpa only [indY, expect, Bool.false_eq_true, ite_true, ite_false, mul_one, mul_zero,
      add_zero] using h.symm
  have hindV : variance p indY = q * (1 - q) := by
    rw [show indY = (fun b : Bool => if b = true then (1 : ℝ) else 0) ∘ Y from rfl,
      ← variance_map, variance_ind]
  have hmean : q * μ₁ + (1 - q) * μ₀ = μ := by
    have h := expect_condExpectOn p Y X
    rw [expect, Fintype.sum_bool, hqf] at h
    exact h
  have hcov : cov p X indY = q * (μ₁ - μ) := by
    rw [cov_eq_expect_mul_sub, hindE, show expect p (fun ω => X ω * indY ω) = q * μ₁ by
      have h := sum_conditionalSnd_map p Y fun b ω => X ω * if b then (1 : ℝ) else 0
      rw [← sum_map_mul p Y (fun b => ∑ y, (conditionalSnd (p.map fun a => (Y a, a)) b y).toReal *
        (X y * if b then (1 : ℝ) else 0)), Fintype.sum_bool] at h
      simpa only [indY, expect, μ₁, condExpectOn, Bool.false_eq_true, ite_true, ite_false,
        mul_one, mul_zero, sum_const_zero, add_zero] using h.symm]
    ring
  change expectedCondVar p Y X = variance p X - cov p X indY ^ 2 / variance p indY
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', variance_sub_expectedCondVar,
    hindV, hcov, variance, expect_condExpectOn, Fintype.sum_bool, hqf]
  change (q * (μ₁ - μ)) ^ 2 / (q * (1 - q)) = q * (μ₁ - μ) ^ 2 + (1 - q) * (μ₀ - μ) ^ 2
  by_cases hq0 : q = 0
  · rw [hq0] at hmean ⊢
    rw [show μ₀ = μ by linarith]
    ring
  · by_cases hq1 : q = 1
    · rw [hq1] at hmean ⊢
      rw [show μ₁ = μ by linarith]
      ring
    · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
      rw [show μ₀ - μ = -q * (μ₁ - μ) / (1 - q) by rw [eq_div_iff h1q]; linarith]
      field_simp [hq0, h1q]
      ring

private example :
    let p : PMF Bool := PMF.pure true
    variance p (fun b => if b then 1 else 0) -
      expectedCondVar p id (fun b => if b then 1 else 0) =
      variance (p.map id) (condExpectOn p id (fun b => if b then 1 else 0)) :=
  variance_sub_expectedCondVar _ _ _

end Cslib.Probability.PMF
