/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.MeasureTheory.Function.L2Space
import CslibFrontier.Foundations.MeasureTheory.Function.L2Space
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Linear prediction and the Levinson-Durbin recursion

A sample of a stationary process is predicted by a linear combination of the `m` samples before it.
The prediction error is the output of a filter, here a polynomial `A` in the unit delay with
`A.coeff 0 = 1`. The recursion finds the best filter for `m + 1` from the best one for `m` and its
reversal, which gives the backward prediction.

Processes are sequences in a real inner product space, such as random variables with the inner
product `E[X Y]`, or the shifts of a signal. Stationary means wide-sense stationary: `⟪x i, x j⟫`
only depends on `i - j`. There is no condition on the mean. The normal equations for the filter `A`
and the autocorrelation `r` are `filter r j A = 0` for `1 ≤ j ≤ m`: by
`HasAutocorrelation.inner_filter` the error is then orthogonal to the `m` samples.

## Main definitions

* `Cslib.LinearPrediction.filter`: the output of a filter at a time.
* `Cslib.LinearPrediction.levinson`: the recursion, which gives the filter and its squared error.
* `Cslib.LinearPrediction.reflection`: the reflection coefficients.
* `Cslib.LinearPrediction.stepUp`, `Cslib.LinearPrediction.stepDown`: from reflection coefficients
  to the filter, and one step back.
* `Cslib.LinearPrediction.HasAutocorrelation`: stationary sequences.

## Main results

* `Cslib.LinearPrediction.HasAutocorrelation.levinson_spec`: the filter solves the normal equations
  and has the given squared error, also if a prediction is perfect.
* `Cslib.LinearPrediction.error_levinson_eq_sum`: the error from the filter and the autocorrelation.
* `Cslib.LinearPrediction.levinson_one`, `Cslib.LinearPrediction.levinson_two`: the predictors with
  memory one and two.
* `Cslib.LinearPrediction.HasAutocorrelation.norm_filter_levinson_le`: it is the best predictor.
* `Cslib.LinearPrediction.HasAutocorrelation.norm_filter_levinson_reflect_le`: the reversed filter
  is the best backward predictor.
* `Cslib.LinearPrediction.HasAutocorrelation.abs_reflection_le_one`: the bound on the reflection
  coefficients.
* `Cslib.LinearPrediction.HasAutocorrelation.filter_of_filter_eq_zero`: a filter with an output
  orthogonal to the past whitens the sequence.
* `Cslib.LinearPrediction.hasAutocorrelation_toLp`: random variables with finite second moments.
* `Cslib.LinearPrediction.stepUpOnce_stepDown`: a step up inverts a step down.
* `Cslib.LinearPrediction.stepDown_stepUp`: a step down inverts a step up.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §§4.3
  to 4.5 and Problem 4.8, p. 126
-/

public section

open MeasureTheory Polynomial
open scoped InnerProductSpace

namespace Cslib.LinearPrediction

/-! ### Filters -/

section Filter

variable {K E : Type*} [Semiring K] [AddCommMonoid E] [Module K E]

/-- The output `∑ k, A.coeff k • x (n - k)` at the time `n` of the filter `A`, a polynomial in the
unit delay, for the input `x`. -/
@[expose] def filter (x : ℤ → E) (n : ℤ) : K[X] →ₗ[K] E :=
  Polynomial.lsum fun k => LinearMap.toSpanSingleton K E (x (n - k))

theorem filter_eq_sum_range (x : ℤ → E) (n : ℤ) {A : K[X]} {m : ℕ} (hA : A.natDegree < m) :
    filter x n A = ∑ k ∈ Finset.range m, A.coeff k • x (n - k) :=
  A.sum_over_range' (f := fun k a => a • x (n - k)) (fun _ => zero_smul _ _) m hA

/-- The output of a filter of degree less than `m`, as a sum over `Fin m`. -/
theorem filter_eq_sum_fin (x : ℤ → E) (n : ℤ) {A : K[X]} {m : ℕ} (hA : A.degree < m) :
    filter x n A = ∑ k : Fin m, A.coeff k • x (n - (k : ℕ)) := by
  rw [Fin.sum_univ_eq_sum_range fun k => A.coeff k • x (n - k)]
  by_cases h0 : A = 0
  · simp [h0]
  · exact filter_eq_sum_range x n ((natDegree_lt_iff_degree_lt h0).2 hA)

/-- The output of the reversed filter is the output of the filter for the reversed input. -/
theorem filter_reflect (x : ℤ → E) (n : ℤ) {A : K[X]} {N : ℕ} (hA : A.natDegree ≤ N) :
    filter x n (A.reflect N) = filter (fun k => x (-k)) (N - n) A := by
  have h : (A.reflect N).natDegree < N + 1 :=
    Nat.lt_succ_of_le (natDegree_reflect_le.trans (max_le le_rfl hA))
  rw [filter_eq_sum_range x n h, filter_eq_sum_range _ _ (Nat.lt_succ_of_le hA),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [coeff_reflect, Nat.add_sub_cancel, revAt_le (Nat.sub_le N k), Nat.sub_sub_self hk',
    Nat.cast_sub hk']
  congr 2
  ring

/-- For an even sequence the reversed filter has the reversed output. -/
theorem filter_reflect_of_even {x : ℤ → E} (hx : x.Even) (n : ℤ) {A : K[X]} {N : ℕ}
    (hA : A.natDegree ≤ N) : filter x n (A.reflect N) = filter x (N - n) A := by
  rw [filter_reflect x n hA, funext hx]

@[simp] theorem filter_monomial (x : ℤ → E) (n : ℤ) (k : ℕ) (c : K) :
    filter x n (monomial k c) = c • x (n - k) := by
  simp [filter]

/-- The output of the filter `1 - a z⁻¹`. -/
theorem filter_one_sub_C_mul_X {K E : Type*} [Ring K] [AddCommGroup E] [Module K E] (x : ℤ → E)
    (n : ℤ) (a : K) : filter x n (1 - C a * X) = x n - a • x (n - 1) := by
  rw [map_sub, ← monomial_zero_one, C_mul_X_eq_monomial, filter_monomial, filter_monomial]
  simp

/-- Two filters one after the other. -/
theorem filter_filter {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E] (x : ℤ → E)
    (n : ℤ) (A B : K[X]) : filter (fun m => filter x m A) n B = filter x n (A * B) := by
  induction B using Polynomial.induction_on' with
  | add B B' h h' => rw [map_add, h, h', mul_add, map_add]
  | monomial j b =>
    rw [filter_monomial]
    induction A using Polynomial.induction_on' with
    | add A A' h h' => rw [map_add, smul_add, h, h', add_mul, map_add]
    | monomial i a =>
      rw [filter_monomial, monomial_mul_monomial, filter_monomial, smul_smul, mul_comm b,
        Nat.cast_add, sub_sub, add_comm (j : ℤ)]

/-- One more unit of delay. -/
theorem filter_X_mul (x : ℤ → E) (n : ℤ) (A : K[X]) :
    filter x n (X * A) = filter x (n - 1) A := by
  induction A using Polynomial.induction_on' with
  | add A B h h' => rw [mul_add, map_add, map_add, h, h']
  | monomial k a =>
    rw [X_mul_monomial, filter_monomial, filter_monomial, Nat.cast_succ, sub_sub, add_comm (1 : ℤ)]

end Filter

/-! ### Step up and step down -/

section StepUp

variable {K : Type*} [Semiring K]

/-- One step of the step-up procedure, from memory `m` to `m + 1`, with the reflection coefficient
`c`. -/
@[expose] noncomputable def stepUpOnce (m : ℕ) (c : K) (A : K[X]) : K[X] :=
  A + C c * A.reflect (m + 1)

/-- The step-up procedure: the filter with memory `m` and the reflection coefficients `κ 0`, …,
`κ (m - 1)`, often written `K_1`, …, `K_m`. -/
@[expose] noncomputable def stepUp (κ : ℕ → K) : ℕ → K[X]
  | 0 => 1
  | m + 1 => stepUpOnce m (κ m) (stepUp κ m)

theorem natDegree_stepUp_le (κ : ℕ → K) (m : ℕ) : (stepUp κ m).natDegree ≤ m := by
  induction m with
  | zero => simp [stepUp]
  | succ m ih =>
    refine natDegree_add_le_of_degree_le (ih.trans m.le_succ) ((natDegree_C_mul_le _ _).trans ?_)
    exact natDegree_reflect_le.trans (max_le le_rfl (ih.trans m.le_succ))

theorem coeff_zero_stepUp (κ : ℕ → K) (m : ℕ) : (stepUp κ m).coeff 0 = 1 := by
  induction m with
  | zero => simp [stepUp]
  | succ m ih =>
    rw [stepUp, stepUpOnce, coeff_add, ih, coeff_C_mul, coeff_reflect, revAt_le (Nat.zero_le _),
      Nat.sub_zero, coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (natDegree_stepUp_le κ m)), mul_zero, add_zero]

/-- The last coefficient is the last reflection coefficient. -/
theorem coeff_stepUp_succ (κ : ℕ → K) (m : ℕ) : (stepUp κ (m + 1)).coeff (m + 1) = κ m := by
  rw [stepUp, stepUpOnce, coeff_add, coeff_eq_zero_of_natDegree_lt
    (Nat.lt_succ_of_le (natDegree_stepUp_le κ m)), coeff_C_mul, coeff_reflect, revAt_le le_rfl,
    Nat.sub_self, coeff_zero_stepUp, mul_one, zero_add]

/-- The step for the reversed filter. -/
theorem reflect_stepUp_succ (κ : ℕ → K) (m : ℕ) : (stepUp κ (m + 1)).reflect (m + 1) =
    (stepUp κ m).reflect (m + 1) + C (κ m) * stepUp κ m := by
  rw [stepUp, stepUpOnce, reflect_add, reflect_C_mul, reflect_reflect]

/-- The filter with memory `m` depends only on the first `m` reflection coefficients. -/
theorem stepUp_congr {κ κ' : ℕ → K} {m : ℕ} (h : ∀ i < m, κ i = κ' i) :
    stepUp κ m = stepUp κ' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [stepUp, stepUp, ih fun i hi => h i (hi.trans m.lt_succ_self),
      h m m.lt_succ_self]

end StepUp

section StepDown

variable {K : Type*} [DivisionRing K]

/-- One step of the step-down procedure, from memory `m + 1` to `m`. It divides by `1 - c ^ 2` for
the last coefficient `c`, so it is meaningful for `c ^ 2 ≠ 1`. -/
@[expose] noncomputable def stepDown (m : ℕ) (A : K[X]) : K[X] :=
  C (1 - A.coeff (m + 1) ^ 2)⁻¹ * (A - C (A.coeff (m + 1)) * A.reflect (m + 1))

/-- **A step down inverts a step up**, if the square of the reflection coefficient is not one. -/
theorem stepDown_stepUp {κ : ℕ → K} {m : ℕ} (h : κ m ^ 2 ≠ 1) :
    stepDown m (stepUp κ (m + 1)) = stepUp κ m := by
  rw [stepDown, coeff_stepUp_succ, reflect_stepUp_succ, stepUp, stepUpOnce]
  have h' : stepUp κ m + C (κ m) * (stepUp κ m).reflect (m + 1) -
      C (κ m) * ((stepUp κ m).reflect (m + 1) + C (κ m) * stepUp κ m) =
        C (1 - κ m ^ 2) * stepUp κ m := by
    rw [map_sub, map_one, map_pow]; noncomm_ring
  rw [h', ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm h)), map_one, one_mul]

/-- **A step up inverts a step down**, if the square of the last coefficient is not one. -/
theorem stepUpOnce_stepDown {A : K[X]} {m : ℕ}
    (h : A.coeff (m + 1) ^ 2 ≠ 1) :
    stepUpOnce m (A.coeff (m + 1)) (stepDown m A) = A := by
  have h' : 1 - A.coeff (m + 1) ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hc : Commute (A.coeff (m + 1)) (1 - A.coeff (m + 1) ^ 2)⁻¹ :=
    ((Commute.one_right _).sub_right ((Commute.refl _).pow_right 2)).inv_right₀
  rw [stepUpOnce, stepDown, reflect_C_mul, reflect_sub, reflect_C_mul, reflect_reflect,
    ← mul_assoc, ← C_mul, hc.eq, C_mul, mul_assoc, ← mul_add]
  have h₂ : A - C (A.coeff (m + 1)) * A.reflect (m + 1) +
      C (A.coeff (m + 1)) * (A.reflect (m + 1) - C (A.coeff (m + 1)) * A) =
        C (1 - A.coeff (m + 1) ^ 2) * A := by
    rw [map_sub, map_one, map_pow]; noncomm_ring
  rw [h₂, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h', map_one, one_mul]

end StepDown

/-! ### The Levinson-Durbin recursion -/

section Field

variable {K : Type*} [Field K]

/-- A prediction error filter with its mean squared error. -/
@[ext] structure Predictor (K : Type*) [Semiring K] where
  /-- The prediction error filter, a polynomial in the unit delay. -/
  poly : K[X]
  /-- The mean squared prediction error. -/
  error : K

/-- The reflection coefficient of the step from the predictor `P` with memory `m` to `m + 1`. It is
zero by convention if the error of `P` is zero. -/
@[expose] noncomputable def Predictor.nextReflection (r : ℤ → K) (m : ℕ) (P : Predictor K) : K :=
  -filter r (m + 1) P.poly / P.error

/-- The Levinson-Durbin recursion: the predictor with memory `m` for the autocorrelation `r`. After
an error zero the reflection coefficients are zero by convention and the filter does not change. -/
@[expose] noncomputable def levinson (r : ℤ → K) : ℕ → Predictor K
  | 0 => ⟨1, r 0⟩
  | m + 1 =>
    let P := levinson r m
    let c := P.nextReflection r m
    ⟨stepUpOnce m c P.poly, P.error * (1 - c ^ 2)⟩

/-- The reflection coefficient of the step from memory `m` to `m + 1`, often written `K_{m+1}`. -/
@[expose] noncomputable def reflection (r : ℤ → K) (m : ℕ) : K :=
  (levinson r m).nextReflection r m

theorem poly_levinson_succ (r : ℤ → K) (m : ℕ) : (levinson r (m + 1)).poly =
    (levinson r m).poly + C (reflection r m) * (levinson r m).poly.reflect (m + 1) := rfl

theorem error_levinson_succ (r : ℤ → K) (m : ℕ) : (levinson r (m + 1)).error =
    (levinson r m).error * (1 - reflection r m ^ 2) := rfl

theorem poly_levinson_eq_stepUp (r : ℤ → K) (m : ℕ) :
    (levinson r m).poly = stepUp (reflection r) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [poly_levinson_succ, ih, stepUp, stepUpOnce]

theorem natDegree_levinson_le (r : ℤ → K) (m : ℕ) : (levinson r m).poly.natDegree ≤ m := by
  rw [poly_levinson_eq_stepUp]; exact natDegree_stepUp_le _ m

theorem coeff_zero_levinson (r : ℤ → K) (m : ℕ) : (levinson r m).poly.coeff 0 = 1 := by
  rw [poly_levinson_eq_stepUp, coeff_zero_stepUp]

/-- The last coefficient is the last reflection coefficient. -/
theorem coeff_levinson_succ (r : ℤ → K) (m : ℕ) :
    (levinson r (m + 1)).poly.coeff (m + 1) = reflection r m := by
  rw [poly_levinson_eq_stepUp, coeff_stepUp_succ]

private theorem filter_levinson_succ {r : ℤ → K} (hr : r.Even) (m : ℕ) (j : ℤ) :
    filter r j (levinson r (m + 1)).poly = filter r j (levinson r m).poly +
      reflection r m * filter r ((m + 1 : ℕ) - j) (levinson r m).poly := by
  rw [poly_levinson_succ, map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul,
    filter_reflect_of_even hr j ((natDegree_levinson_le r m).trans m.le_succ)]

private theorem filter_neg_levinson (r : ℤ → K) (m : ℕ) :
    filter (fun k => r (-k)) 0 (levinson r m).poly = (levinson r m).error := by
  induction m with
  | zero => simp [levinson, filter_eq_sum_range _ 0 (natDegree_one.trans_lt one_pos)]
  | succ m ih =>
    rw [poly_levinson_succ, map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul, ih,
      filter_reflect _ 0 ((natDegree_levinson_le r m).trans m.le_succ), error_levinson_succ]
    simp only [neg_neg, sub_zero, Nat.cast_succ]
    by_cases h : (levinson r m).error = 0
    · simp [reflection, Predictor.nextReflection, h]
    · have hκ : reflection r m * (levinson r m).error = -filter r (m + 1) (levinson r m).poly :=
        div_mul_cancel₀ _ h
      linear_combination reflection r m * hκ

/-- The error of the recursion is `∑ k ≤ m, a k * r k` for the coefficients `a k` of the filter. -/
theorem error_levinson_eq_sum (r : ℤ → K) (m : ℕ) :
    (levinson r m).error = ∑ k ∈ Finset.range (m + 1), (levinson r m).poly.coeff k * r k := by
  rw [← filter_neg_levinson,
    filter_eq_sum_range _ 0 (Nat.lt_succ_of_le (natDegree_levinson_le r m))]
  simp only [zero_sub, neg_neg, smul_eq_mul]

/-- The output at lag zero of the filter of the recursion, for the autocorrelation as input, is the
error. -/
theorem filter_zero_levinson {r : ℤ → K} (hr : r.Even) (m : ℕ) :
    filter r 0 (levinson r m).poly = (levinson r m).error := by
  rw [← filter_neg_levinson, funext hr]

/-- The recursion keeps the normal equations, if the error is zero only together with the next
correlation. -/
theorem filter_levinson {r : ℤ → K} (hr : r.Even) {m : ℕ}
    (hD : ∀ i < m, (levinson r i).error = 0 → filter r (i + 1) (levinson r i).poly = 0) :
    ∀ j ∈ Finset.Icc 1 m, filter r j (levinson r m).poly = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro j hjm
    have hj := ih fun i hi => hD i (hi.trans m.lt_succ_self)
    rw [Finset.mem_Icc] at hjm
    rw [filter_levinson_succ hr]
    rcases hjm.2.eq_or_lt with rfl | h
    · rw [sub_self, filter_zero_levinson hr, Nat.cast_succ]
      by_cases h : (levinson r m).error = 0
      · rw [h, mul_zero, hD m m.lt_succ_self h, add_zero]
      · rw [reflection, Predictor.nextReflection, div_mul_cancel₀ _ h, add_neg_cancel]
    · rw [hj j (Finset.mem_Icc.2 ⟨hjm.1, by omega⟩), ← Nat.cast_sub hjm.2,
        hj (m + 1 - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩), mul_zero, add_zero]

/-- The predictor with memory one, in terms of the autocorrelation. -/
theorem levinson_one (r : ℤ → K) :
    levinson r 1 = ⟨1 - C (r 1 / r 0) * X, (r 0 ^ 2 - r 1 ^ 2) / r 0⟩ := by
  have h : reflection r 0 = -r 1 / r 0 := by
    simp [reflection, Predictor.nextReflection, levinson,
      filter_eq_sum_range _ _ (natDegree_one.trans_lt one_pos)]
  refine Predictor.ext ?_ ?_
  · rw [poly_levinson_succ, h]; simp [levinson, neg_div, sub_eq_add_neg]
  · rw [error_levinson_succ, h]
    by_cases h₀ : r 0 = 0
    · simp [levinson, h₀]
    · simp only [levinson]; field_simp

/-- **The predictor with memory two**, in terms of the autocorrelation. -/
theorem levinson_two {r : ℤ → K} (h₀ : r 0 ≠ 0) (h₁ : r 0 ^ 2 - r 1 ^ 2 ≠ 0) :
    levinson r 2 = ⟨1 - C (r 1 * (r 0 - r 2) / (r 0 ^ 2 - r 1 ^ 2)) * X -
        C ((r 0 * r 2 - r 1 ^ 2) / (r 0 ^ 2 - r 1 ^ 2)) * X ^ 2,
      (r 0 - r 2) * (r 0 ^ 2 + r 0 * r 2 - 2 * r 1 ^ 2) / (r 0 ^ 2 - r 1 ^ 2)⟩ := by
  have hp := congrArg Predictor.poly (levinson_one r)
  have he := congrArg Predictor.error (levinson_one r)
  simp only at hp he
  have hκ₁ : reflection r 1 = -(r 0 * r 2 - r 1 ^ 2) / (r 0 ^ 2 - r 1 ^ 2) := by
    have hf : filter r ((1 : ℕ) + 1) (levinson r 1).poly = r 2 - r 1 / r 0 * r 1 := by
      rw [hp, filter_one_sub_C_mul_X]
      simp [one_add_one_eq_two]
    rw [reflection, Predictor.nextReflection, he, hf]
    field_simp
  refine Predictor.ext ?_ ?_
  · have hx : (1 - C (r 1 / r 0) * X).reflect 2 = X ^ 2 - C (r 1 / r 0) * X := by
      have h := reflect_C_mul_X_pow 2 1 (c := r 1 / r 0)
      rw [revAt_le one_le_two, pow_one] at h
      rw [reflect_sub, h, reflect_one]
      simp
    have hc : r 1 / r 0 + -((r 0 * r 2 - r 1 ^ 2) / (r 0 ^ 2 - r 1 ^ 2)) * (r 1 / r 0) =
        r 1 * (r 0 - r 2) / (r 0 ^ 2 - r 1 ^ 2) := by
      field_simp
      ring
    have hC := congrArg C hc
    rw [C_add, C_mul, C_neg] at hC
    rw [poly_levinson_succ, hκ₁, hp, hx, neg_div _ (r 0 * r 2 - r 1 ^ 2), C_neg]
    linear_combination -X * hC
  · rw [error_levinson_succ, he, hκ₁]
    field_simp
    ring

end Field

/-! ### Stationary sequences -/

section Stationary

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ}

/-- `x` is wide-sense stationary with the autocorrelation `r`. -/
@[expose] def HasAutocorrelation (x : ℤ → E) (r : ℤ → ℝ) : Prop :=
  ∀ i j, ⟪x i, x j⟫_ℝ = r (i - j)

private theorem norm_sq_eq_add {u v : E} (h : ⟪u, v - u⟫_ℝ = 0) :
    ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖v - u‖ ^ 2 := by
  have := norm_add_sq_real u (v - u)
  rwa [add_sub_cancel, h, mul_zero, add_zero] at this

namespace HasAutocorrelation

theorem even (h : HasAutocorrelation x r) : r.Even := fun j => by
  have h₁ := h j 0
  have h₂ := h 0 j
  rw [real_inner_comm, h₁] at h₂
  simpa using h₂.symm

theorem inner_filter (h : HasAutocorrelation x r) (n j : ℤ) (A : ℝ[X]) :
    ⟪filter x n A, x (n - j)⟫_ℝ = filter r j A := by
  rw [filter_eq_sum_range x n A.natDegree.lt_succ_self, filter_eq_sum_range r j
    A.natDegree.lt_succ_self, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, h]
  congr 2; ring

/-- The inner product of two filter outputs at two times. -/
theorem inner_filter_filter (h : HasAutocorrelation x r) (i j : ℤ) (A B : ℝ[X]) {m : ℕ}
    (hB : B.natDegree < m) :
    ⟪filter x i A, filter x j B⟫_ℝ =
      ∑ k ∈ Finset.range m, B.coeff k * filter r (i - j + k) A := by
  rw [filter_eq_sum_range x j hB, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right, ← h.inner_filter i]
  congr 3; ring

theorem inner_filter_filter_self (h : HasAutocorrelation x r) (n : ℤ) (A B : ℝ[X]) {m : ℕ}
    (hB : B.natDegree < m) :
    ⟪filter x n A, filter x n B⟫_ℝ = ∑ k ∈ Finset.range m, B.coeff k * filter r k A := by
  simp only [h.inner_filter_filter n n A B hB, sub_self, zero_add]

/-- A filter `B` of memory `m` sees only the term at lag zero of an error orthogonal to the past. -/
theorem inner_filter_eq (h : HasAutocorrelation x r) (n : ℤ) {A B : ℝ[X]} {m : ℕ}
    (hA : ∀ j ∈ Finset.Icc 1 m, filter r j A = 0) (hB : B.natDegree ≤ m) :
    ⟪filter x n A, filter x n B⟫_ℝ = B.coeff 0 * filter r 0 A := by
  rw [h.inner_filter_filter_self n A B (Nat.lt_succ_of_le hB), Finset.sum_range_succ',
    Finset.sum_eq_zero fun k hk => ?_, zero_add, Nat.cast_zero]
  rw [hA (k + 1) (Finset.mem_Icc.2 ⟨by omega, Finset.mem_range.1 hk⟩), mul_zero]

/-- **A filter with an output orthogonal to the past whitens the sequence**: if the output is
orthogonal to every earlier value, then the outputs are white noise. The sequence is then
autoregressive, if `A.coeff 0 = 1`. -/
theorem filter_of_filter_eq_zero (h : HasAutocorrelation x r) {A : ℝ[X]}
    (hA : ∀ k : ℕ, filter r (k + 1) A = 0) :
    HasAutocorrelation (fun n => filter x n A) (Pi.single 0 (A.coeff 0 * filter r 0 A)) := by
  have hlt {i j : ℤ} (hij : i < j) : ⟪filter x j A, filter x i A⟫_ℝ = 0 := by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + d + 1 := ⟨(j - i - 1).toNat, by omega⟩
    rw [h.inner_filter_filter _ _ A A A.natDegree.lt_succ_self]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show i + d + 1 - i + (k : ℤ) = (d + k : ℕ) + 1 by push_cast; ring, hA, mul_zero]
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [real_inner_comm, hlt hij, Pi.single_eq_of_ne (by omega)]
  · rw [sub_self, Pi.single_eq_same]
    refine h.inner_filter_eq i (fun k hk => ?_) le_rfl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.1 hk).1
    exact_mod_cast hA k
  · rw [hlt hij, Pi.single_eq_of_ne (by omega)]

/-- **The Levinson-Durbin recursion** solves the normal equations of every stationary sequence, also
if it is deterministic, and `(levinson r m).error` is the squared error. -/
theorem levinson_spec (h : HasAutocorrelation x r) (m : ℕ) :
    (∀ n, ‖filter x n (levinson r m).poly‖ ^ 2 = (levinson r m).error) ∧
      ∀ j ∈ Finset.Icc 1 m, filter r j (levinson r m).poly = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hc := filter_levinson h.even (m := m) fun i hi h0 => by
      have hn := (ih i hi).1 0
      rw [h0, sq_eq_zero_iff] at hn
      have := h.inner_filter 0 (i + 1) (levinson r i).poly
      rw [← this]
      exact abs_nonpos_iff.1 ((abs_real_inner_le_norm _ _).trans_eq (by rw [hn, zero_mul]))
    refine ⟨fun n => ?_, hc⟩
    rw [← real_inner_self_eq_norm_sq, h.inner_filter_eq n hc (natDegree_levinson_le r m),
      coeff_zero_levinson, one_mul, filter_zero_levinson h.even]

/-- The squared error of any filter `B` with memory `m` and the coefficient one at lag zero. -/
theorem norm_filter_sq_eq (h : HasAutocorrelation x r) (n : ℤ) {B : ℝ[X]} {m : ℕ}
    (hB : B.natDegree ≤ m) (h0 : B.coeff 0 = 1) :
    ‖filter x n B‖ ^ 2 = (levinson r m).error + ‖filter x n (B - (levinson r m).poly)‖ ^ 2 := by
  obtain ⟨h₁, h₂⟩ := h.levinson_spec m
  have hd : (B - (levinson r m).poly).natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (max_le hB (natDegree_levinson_le r m))
  have ho := h.inner_filter_eq n h₂ hd
  rw [coeff_sub, h0, coeff_zero_levinson, sub_self, zero_mul, map_sub] at ho
  rw [norm_sq_eq_add ho, h₁, map_sub]

/-- **The filter of the recursion is the best one-step predictor** with memory `m`: any filter `B`
with this memory and the coefficient one at lag zero has at least its error. -/
theorem norm_filter_levinson_le (h : HasAutocorrelation x r) (n : ℤ) {B : ℝ[X]} {m : ℕ}
    (hB : B.natDegree ≤ m) (h0 : B.coeff 0 = 1) :
    ‖filter x n (levinson r m).poly‖ ≤ ‖filter x n B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h.norm_filter_sq_eq n hB h0,
    (h.levinson_spec m).1]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem error_levinson_nonneg (h : HasAutocorrelation x r) (m : ℕ) : 0 ≤ (levinson r m).error := by
  rw [← (h.levinson_spec m).1 0]; positivity

/-- More memory does not increase the error. -/
theorem antitone_error_levinson (h : HasAutocorrelation x r) :
    Antitone fun m => (levinson r m).error :=
  antitone_nat_of_succ_le fun m => by
    rw [← (h.levinson_spec m).1 0, ← (h.levinson_spec (m + 1)).1 0]
    gcongr
    exact h.norm_filter_levinson_le 0 ((natDegree_levinson_le r m).trans m.le_succ)
      (coeff_zero_levinson r m)

/-- Reflection coefficients have magnitude at most one. -/
theorem abs_reflection_le_one (h : HasAutocorrelation x r) (m : ℕ) : |reflection r m| ≤ 1 := by
  rcases (h.error_levinson_nonneg m).eq_or_lt with h0 | h0
  · simp [reflection, Predictor.nextReflection, ← h0]
  · have h₁ := h.error_levinson_nonneg (m + 1)
    rw [error_levinson_succ] at h₁
    exact (sq_le_one_iff_abs_le_one _).1 (sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ h0))

/-- The magnitude is less than one as long as the next error is not zero. -/
theorem abs_reflection_lt_one (h : HasAutocorrelation x r) {m : ℕ}
    (hD : (levinson r (m + 1)).error ≠ 0) : |reflection r m| < 1 := by
  refine (h.abs_reflection_le_one m).lt_of_ne fun h' => hD ?_
  rw [error_levinson_succ, ← sq_abs, h', one_pow, sub_self, mul_zero]

/-- **Backward prediction**: the output of the reversed filter, the error of a prediction of
`x (n - m - 1)` from the `m` samples after it, is orthogonal to these samples and has the same mean
square as the forward error. -/
theorem levinson_reflect_spec (h : HasAutocorrelation x r) (m : ℕ) (n : ℤ) :
    ‖filter x n ((levinson r m).poly.reflect (m + 1))‖ ^ 2 = (levinson r m).error ∧
      ∀ j ∈ Finset.Icc 1 m,
        ⟪filter x n ((levinson r m).poly.reflect (m + 1)), x (n - j)⟫_ℝ = 0 := by
  have hd := (natDegree_levinson_le r m).trans m.le_succ
  have hj : ∀ j ∈ Finset.Icc 1 m, filter r j ((levinson r m).poly.reflect (m + 1)) = 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [filter_reflect_of_even h.even _ hd,
      show ((m + 1 : ℕ) : ℤ) - j = ((m + 1 - j : ℕ) : ℤ) by push_cast [hj.2.trans m.le_succ]; ring]
    exact (h.levinson_spec m).2 _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  refine ⟨?_, fun j hm => by rw [h.inner_filter]; exact hj j hm⟩
  have hr : ((levinson r m).poly.reflect (m + 1)).natDegree < m + 1 + 1 :=
    Nat.lt_succ_of_le (natDegree_reflect_le.trans (max_le le_rfl hd))
  rw [← real_inner_self_eq_norm_sq, h.inner_filter_filter_self n _ _ hr, Finset.sum_range_succ,
    Finset.sum_eq_zero fun k hk => ?_, zero_add, coeff_reflect, revAt_le le_rfl, Nat.sub_self,
    coeff_zero_levinson, one_mul, filter_reflect_of_even h.even _ hd, sub_self,
    ← (h.levinson_spec m).1 n, ← real_inner_self_eq_norm_sq,
    h.inner_filter_eq n (h.levinson_spec m).2 (natDegree_levinson_le r m), coeff_zero_levinson,
    one_mul]
  rcases k.eq_zero_or_pos with rfl | hk0
  · rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (natDegree_levinson_le r m)), zero_mul]
  · rw [hj k (Finset.mem_Icc.2 ⟨hk0, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)⟩), mul_zero]

/-- **The reversed filter gives the best backward prediction**: any filter `B` that combines
`x (n - m - 1)`, with the coefficient one, and the `m` samples after it has at least its error. -/
theorem norm_filter_levinson_reflect_le (h : HasAutocorrelation x r) (n : ℤ) {B : ℝ[X]} {m : ℕ}
    (hB : B.natDegree ≤ m + 1) (h0 : B.coeff 0 = 0) (h1 : B.coeff (m + 1) = 1) :
    ‖filter x n ((levinson r m).poly.reflect (m + 1))‖ ≤ ‖filter x n B‖ := by
  set R := (levinson r m).poly.reflect (m + 1) with hR
  have hd := natDegree_levinson_le r m
  have hR0 : R.coeff 0 = 0 := by
    rw [hR, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hd)]
  have hR1 : R.coeff (m + 1) = 1 := by
    rw [hR, coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_zero_levinson]
  have hdeg : (B - R).natDegree < m + 1 + 1 := Nat.lt_succ_of_le <|
    (natDegree_sub_le _ _).trans (max_le hB
      (natDegree_reflect_le.trans (max_le le_rfl (hd.trans m.le_succ))))
  have ho : ⟪filter x n R, filter x n (B - R)⟫_ℝ = 0 := by
    rw [h.inner_filter_filter_self n _ _ hdeg]
    refine Finset.sum_eq_zero fun k hk => ?_
    rcases k.eq_zero_or_pos with rfl | hk0
    · rw [coeff_sub, h0, hR0, sub_self, zero_mul]
    · rcases (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).eq_or_lt with rfl | hk1
      · rw [coeff_sub, h1, hR1, sub_self, zero_mul]
      · rw [← h.inner_filter n, (h.levinson_reflect_spec m n).2 k
          (Finset.mem_Icc.2 ⟨hk0, Nat.lt_succ_iff.1 hk1⟩), mul_zero]
  rw [map_sub] at ho
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_add ho]
  exact le_add_of_nonneg_right (sq_nonneg _)

end HasAutocorrelation

/-- Random variables with finite second moments whose moments `E[X i * X j]` only depend on `i - j`
are a stationary sequence in `L²`. -/
theorem hasAutocorrelation_toLp {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℤ → Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (h : ∀ i j, ∫ ω, X i ω * X j ω ∂μ = r (i - j)) :
    HasAutocorrelation (fun n => (hX n).toLp (X n)) r := fun i j => by
  rw [ForMathlib.MeasureTheory.L2.inner_toLp_toLp, ← h]
  simp only [conj_trivial]

end Stationary

end Cslib.LinearPrediction
