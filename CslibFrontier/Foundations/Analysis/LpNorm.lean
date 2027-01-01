/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Holder
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# `L^p` norms on finite types

The *`L^p` norm* of a real function `f` on a finite type `α`, for the uniform distribution,
is `‖f‖_p = (𝔼_x |f x| ^ p) ^ (1 / p)` (`Cslib.lpNorm`) [O'Donnell, Section 1.3][ODonnell2014].
Its `p`-th power is the `p`-th absolute moment (`Cslib.lpNorm_rpow`), `‖f‖_2` is the square root
of the second moment (`Cslib.lpNorm_two`), and `‖f‖_1` is the mean absolute value
(`Cslib.lpNorm_one`). The norm of the indicator of a set is its measure to the power `1 / p`
(`Cslib.lpNorm_indicator_one`), and the `L^{1/2}` norm of `f ^ 2` is the square of the mean
absolute value of `f` (`Cslib.lpNorm_half_sq`). See
`CslibFrontier.Foundations.Analysis.LpNormMeasure` for its agreement with Mathlib's
`MeasureTheory.lpNorm`.

The norm is invariant under equivalences (`Cslib.lpNorm_equiv`), on a product `α × β` it is the
iterated norm (`Cslib.lpNorm_prod`), and on a subsingleton type it is the absolute value
(`Cslib.lpNorm_subsingleton`). It is absolutely homogeneous (`Cslib.lpNorm_const_mul`), it
increases with `p` (`Cslib.lpNorm_le_lpNorm_of_exponent_le`), and it is bounded above by the
supremum `‖f‖_∞` (`Cslib.lpNorm_le_of_abs_le`, `Cslib.lpNorm_le_sup'_abs`)
[O'Donnell, Exercise 1.13][ODonnell2014].

## Main definitions

* `Cslib.lpNorm`: the `L^p` norm `‖f‖_p` of a real function on a finite type.

## Main results

* `Cslib.lpNorm_rpow`, `Cslib.lpNorm_two`, `Cslib.lpNorm_two_sq`, `Cslib.lpNorm_one`: the `p`-th
  power of `‖f‖_p` is the `p`-th absolute moment, `‖f‖_2` is the root mean square, and `‖f‖_1` is
  the mean absolute value.
* `Cslib.lpNorm_of_nonneg`, `Cslib.lpNorm_pos`: the norm of a nonnegative function needs no
  absolute values, and the norm of a positive function is positive.
* `Cslib.lpNorm_indicator_one`: the norm of an indicator is a power of the measure of the set.
* `Cslib.lpNorm_half_sq`: the `L^{1/2}` norm of `f ^ 2` is the square of `‖f‖_1`.
* `Cslib.lpNorm_equiv`, `Cslib.lpNorm_prod`, `Cslib.lpNorm_subsingleton`: invariance under
  equivalence, iterated norm on a product, and value on a subsingleton type.
* `Cslib.lpNorm_const_mul`: homogeneity.
* `Cslib.lpNorm_neg`, `Cslib.lpNorm_zero_fn`: negation invariance and zero function norm.
* `Cslib.lpNorm_le_lpNorm_of_exponent_le`, `Cslib.lpNorm_le_of_expect_abs_rpow_le`,
  `Cslib.lpNorm_le_of_abs_le`, `Cslib.lpNorm_le_sup'_abs`: `L^p` norms increase with `p` up to
  `q = ∞`.
* `Cslib.lpNorm_add_le`, `Cslib.lpNorm_sub_le`, `Cslib.lpNorm_expect_le`: Minkowski's triangle and
  finite-average inequalities for `1 ≤ p`.
* `Cslib.abs_expect_sub_le_lpNorm_mul_rpow`: Hölder averaging coupling on a nonempty subset.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

@[expose] public section

namespace Cslib

open Finset
open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The **`L^p` norm** `‖f‖_p = (𝔼_x |f x| ^ p) ^ (1 / p)` of a real function on a finite type, for
the uniform distribution. -/
noncomputable def lpNorm (p : ℝ) (f : α → ℝ) : ℝ :=
  (𝔼 x, |f x| ^ p) ^ p⁻¹

/-- The `p`-th absolute moment is nonnegative. -/
theorem expect_abs_rpow_nonneg (p : ℝ) (f : α → ℝ) : 0 ≤ 𝔼 x, |f x| ^ p :=
  expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p

/-- The `L^p` norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (f : α → ℝ) : 0 ≤ lpNorm p f :=
  Real.rpow_nonneg (expect_abs_rpow_nonneg p f) _

/-- The `p`-th power of `‖f‖_p` is the `p`-th absolute moment. -/
theorem lpNorm_rpow {p : ℝ} (hp : p ≠ 0) (f : α → ℝ) :
    lpNorm p f ^ p = 𝔼 x, |f x| ^ p :=
  Real.rpow_inv_rpow (expect_abs_rpow_nonneg p f) hp

/-- For a nonnegative function, `‖f‖_p = (𝔼_x f x ^ p) ^ (1 / p)` without absolute values; for
a positive function and `p < 0` this is O'Donnell's negative-exponent "norm"
[O'Donnell, Exercise 10.6][ODonnell2014], whose display on printed p. 314 of the arXiv edition
prints the outer exponent as `-1 / p`; `1 / p` is the intended reading, under which a positive
constant is its own norm. For `p < 0` and a function with zeros the two differ: `0 ^ p` is `0`
here, so the indicator of half of a two-point type has `lpNorm (-1)` equal to `2`, while the
book's norm, extended by limits, is `0`. -/
theorem lpNorm_of_nonneg (p : ℝ) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    lpNorm p f = (𝔼 x, f x ^ p) ^ p⁻¹ := by
  simp only [lpNorm, abs_of_nonneg (hf _)]

/-- The `L^p` norm of a positive function on a nonempty type is positive, for every `p`. -/
theorem lpNorm_pos [Nonempty α] (p : ℝ) {f : α → ℝ} (hf : ∀ x, 0 < f x) : 0 < lpNorm p f :=
  Real.rpow_pos_of_pos (expect_pos (fun x _ => Real.rpow_pos_of_pos (abs_pos.2 (hf x).ne') p)
    univ_nonempty) _

/-- `‖f‖_2` is the root mean square of `f`. -/
theorem lpNorm_two (f : α → ℝ) : lpNorm 2 f = √(𝔼 x, f x ^ 2) := by
  have h (x : α) : |f x| ^ (2 : ℝ) = f x ^ 2 := by
    rw [Real.rpow_two, sq_abs]
  simp only [lpNorm, h, Real.sqrt_eq_rpow, one_div]

/-- The square of `‖f‖_2` is the second moment of `f`. -/
theorem lpNorm_two_sq (f : α → ℝ) : lpNorm 2 f ^ 2 = 𝔼 x, f x ^ 2 := by
  rw [lpNorm_two, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]

/-- `‖f‖_1` is the mean absolute value of `f`. -/
theorem lpNorm_one (f : α → ℝ) : lpNorm 1 f = 𝔼 x, |f x| := by
  simp only [lpNorm, Real.rpow_one, inv_one]

/-- For `p ≠ 0`, the `L^p` norm of the indicator of a set is its measure to the power `1 / p`. -/
theorem lpNorm_indicator_one {p : ℝ} (hp : p ≠ 0) (A : Set α) :
    lpNorm p (A.indicator 1) = (𝔼 x, A.indicator (1 : α → ℝ) x) ^ p⁻¹ := by
  have h (x : α) : |A.indicator (1 : α → ℝ) x| ^ p = A.indicator 1 x := by
    by_cases hx : x ∈ A <;> simp [hx, Real.zero_rpow hp]
  simp only [lpNorm, h]

/-- The `L^{1/2}` norm of `f ^ 2` is the square of the mean absolute value of `f`. -/
theorem lpNorm_half_sq (f : α → ℝ) : lpNorm (1 / 2) (fun x => f x ^ 2) = (𝔼 x, |f x|) ^ 2 := by
  have h (x : α) : |f x ^ 2| ^ (2⁻¹ : ℝ) = |f x| := by
    rw [abs_of_nonneg (sq_nonneg _), ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  simp only [lpNorm, one_div, inv_inv, h, Real.rpow_two]

/-! ### Equivalences, products, and subsingletons -/

/-- An equivalence of finite domains preserves the `L^p` norm. -/
theorem lpNorm_equiv (e : α ≃ β) (p : ℝ) (f : β → ℝ) :
    lpNorm p (f ∘ e) = lpNorm p f := by
  rw [lpNorm, Fintype.expect_equiv e (fun x => |(f ∘ e) x| ^ p) (fun y => |f y| ^ p) fun _ => rfl,
    lpNorm]

/-- **The `L^p` norm on a product is the iterated norm**: the norm over `α` of the norms over
`β`. -/
theorem lpNorm_prod (p : ℝ) (f : α × β → ℝ) :
    lpNorm p f = lpNorm p fun a => lpNorm p fun b => f (a, b) := by
  by_cases hp : p = 0
  · simp [lpNorm, hp]
  · rw [lpNorm, Fintype.expect_prod_type, lpNorm]
    congr 1
    refine expect_congr rfl fun a _ => ?_
    rw [abs_of_nonneg (lpNorm_nonneg _ _), lpNorm_rpow hp]

/-- On a type with at most one element, the `L^p` norm at a point is the absolute value. -/
theorem lpNorm_subsingleton [Subsingleton α] {p : ℝ} (hp : p ≠ 0) (f : α → ℝ) (x : α) :
    lpNorm p f = |f x| := by
  have : Nonempty α := ⟨x⟩
  have h : (fun y : α => |f y| ^ p) = fun _ => |f x| ^ p :=
    funext fun y => by rw [Subsingleton.elim y x]
  rw [lpNorm, h, Fintype.expect_const, Real.rpow_rpow_inv (abs_nonneg _) hp]

/-- `L^p` norms are absolutely homogeneous: `‖c f‖_p = |c| ‖f‖_p` for `p ≠ 0`. -/
theorem lpNorm_const_mul {p : ℝ} (hp : p ≠ 0) (c : ℝ) (f : α → ℝ) :
    lpNorm p (fun x => c * f x) = |c| * lpNorm p f := by
  simp only [lpNorm, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← mul_expect]
  rw [Real.mul_rpow (by positivity) (expect_abs_rpow_nonneg p f),
    Real.rpow_rpow_inv (abs_nonneg c) hp]

/-! ### Monotonicity in the exponent -/

/-- **`L^p` norms increase with `p`** [O'Donnell, Exercise 1.13][ODonnell2014]: for the uniform
distribution on a finite type, `‖f‖_p ≤ ‖f‖_q` whenever `0 < p ≤ q`, by the power mean
inequality. This is the finite uniform case of Mathlib's
`MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le` for probability measures. -/
theorem lpNorm_le_lpNorm_of_exponent_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : α → ℝ) :
    lpNorm p f ≤ lpNorm q f := by
  have hq : 0 < q := hp.trans_le hpq
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [lpNorm, Real.zero_rpow (inv_ne_zero hp.ne'), Real.zero_rpow (inv_ne_zero hq.ne')]
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  -- the power mean inequality with exponent `q / p ≥ 1`
  have hpm := Real.rpow_arith_mean_le_arith_mean_rpow (s := univ)
    (fun _ => (Fintype.card α : ℝ)⁻¹) (fun x => |f x| ^ p) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp) (fun _ _ => by positivity)
    ((one_le_div hp).2 hpq)
  simp only [← mul_sum, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp.ne'] at hpm
  have hE (g : α → ℝ) : 𝔼 x, g x = (Fintype.card α : ℝ)⁻¹ * ∑ x, g x := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [← hE, ← hE] at hpm
  calc lpNorm p f = ((𝔼 x, |f x| ^ p) ^ (q / p)) ^ q⁻¹ := by
        rw [lpNorm, ← Real.rpow_mul (expect_abs_rpow_nonneg p f)]
        congr 1; field_simp
    _ ≤ (𝔼 x, |f x| ^ q) ^ q⁻¹ :=
        Real.rpow_le_rpow (by positivity) hpm (inv_nonneg.2 hq.le)
    _ = lpNorm q f := rfl

/-- **`L^p` norms are bounded by uniform bounds**: if `|f x| ≤ C` everywhere with `0 ≤ C`, then
`‖f‖_p ≤ C` for every `p > 0`. -/
theorem lpNorm_le_of_abs_le {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) {f : α → ℝ}
    (hf : ∀ x, |f x| ≤ C) : lpNorm p f ≤ C := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simpa [lpNorm, Real.zero_rpow (inv_ne_zero hp.ne')] using hC
  have hle : (𝔼 x, |f x| ^ p) ≤ C ^ p := by
    calc 𝔼 x, |f x| ^ p ≤ 𝔼 _ : α, C ^ p :=
          Finset.expect_le_expect fun x _ => Real.rpow_le_rpow (abs_nonneg _) (hf x) hp.le
      _ = C ^ p := Fintype.expect_const _
  calc lpNorm p f = (𝔼 x, |f x| ^ p) ^ p⁻¹ := rfl
    _ ≤ (C ^ p) ^ p⁻¹ := Real.rpow_le_rpow (expect_abs_rpow_nonneg p f) hle (inv_nonneg.2 hp.le)
    _ = C := Real.rpow_rpow_inv hC hp.ne'

/-- **`L^p` norms are bounded by the `L^∞` norm** [O'Donnell, Exercise 1.13][ODonnell2014]: on a
nonempty finite type, `‖f‖_p ≤ max_x |f x|` for every `p > 0`. -/
theorem lpNorm_le_sup'_abs [Nonempty α] {p : ℝ} (hp : 0 < p) (f : α → ℝ) :
    lpNorm p f ≤ univ.sup' univ_nonempty (fun x => |f x|) :=
  lpNorm_le_of_abs_le hp
    (le_trans (abs_nonneg (f (Classical.arbitrary α)))
      (le_sup' (fun x => |f x|) (mem_univ (Classical.arbitrary α))))
    fun x => le_sup' (fun y => |f y|) (mem_univ x)

/-- Negating a function preserves `Cslib.lpNorm`. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (f : α → ℝ) :
    lpNorm p (fun x => -f x) = lpNorm p f := by
  simp only [lpNorm, abs_neg]

/-- `Cslib.lpNorm` of the zero function vanishes for `p ≠ 0`. -/
@[simp, scoped grind =]
theorem lpNorm_zero_fn {p : ℝ} (hp : p ≠ 0) :
    lpNorm p (fun _ : α => (0 : ℝ)) = 0 := by
  simp only [lpNorm, abs_zero, Real.zero_rpow hp, expect_const_zero,
    Real.zero_rpow (inv_ne_zero hp)]

/-- Moment-to-norm bound: if `𝔼 x, |f x| ^ p ≤ c ^ p` with `0 < p` and `0 ≤ c`, then
`lpNorm p f ≤ c`. -/
theorem lpNorm_le_of_expect_abs_rpow_le {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) {f : α → ℝ}
    (h : 𝔼 x, |f x| ^ p ≤ c ^ p) : lpNorm p f ≤ c :=
  (Real.rpow_le_rpow (expect_abs_rpow_nonneg p f) h (inv_nonneg.2 hp.le)).trans_eq
    (Real.rpow_rpow_inv hc hp.ne')

/-! ### Minkowski's inequality and subset averaging -/

/-- **Minkowski's triangle inequality** for `Cslib.lpNorm`: for `1 ≤ p`,
`lpNorm p (f + g) ≤ lpNorm p f + lpNorm p g`. -/
theorem lpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (f g : α → ℝ) :
    lpNorm p (fun x => f x + g x) ≤ lpNorm p f + lpNorm p g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases isEmpty_or_nonempty α with hα | hα
  · simp only [lpNorm, univ_eq_empty, expect_empty, Real.zero_rpow (inv_ne_zero hp0.ne'),
      add_zero, le_rfl]
  have hlp (u : α → ℝ) :
      lpNorm p u = (Fintype.card α : ℝ)⁻¹ ^ p⁻¹ * (∑ x : α, |u x| ^ p) ^ (1 / p) := by
    rw [lpNorm, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      Real.mul_rpow (by positivity) (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      one_div]
  rw [hlp, hlp, hlp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.Lp_add_le Finset.univ f g hp) (by positivity)

/-- Triangle inequality for differences in `Cslib.lpNorm`. -/
theorem lpNorm_sub_le {p : ℝ} (hp : 1 ≤ p) (f g h : α → ℝ) :
    lpNorm p (fun x => f x - h x) ≤
      lpNorm p (fun x => f x - g x) + lpNorm p (fun x => g x - h x) := by
  have heq : (fun x => f x - h x) = fun x => (f x - g x) + (g x - h x) :=
    funext fun _ => by ring
  rw [heq]
  exact lpNorm_add_le hp _ _

/-- **Minkowski's integral inequality** for finite averages: for `1 ≤ p` and a finite index set `s`,
`lpNorm p (fun x => 𝔼 i ∈ s, F i x) ≤ 𝔼 i ∈ s, lpNorm p (F i)`. -/
theorem lpNorm_expect_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (s : Finset ι) (F : ι → α → ℝ) :
    lpNorm p (fun x => 𝔼 i ∈ s, F i x) ≤ 𝔼 i ∈ s, lpNorm p (F i) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsum : ∀ t : Finset ι,
      lpNorm p (fun x => ∑ i ∈ t, F i x) ≤ ∑ i ∈ t, lpNorm p (F i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp only [sum_empty, lpNorm_zero_fn hp0.ne', le_rfl]
    | insert a t ha ih =>
      simp only [sum_insert ha]
      exact (lpNorm_add_le hp (F a) (fun x => ∑ i ∈ t, F i x)).trans (add_le_add le_rfl ih)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [expect_empty, lpNorm_zero_fn hp0.ne', le_rfl]
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [lpNorm_const_mul hp0.ne', abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hsum s) (by positivity)

/-- **Hölder averaging coupling**: for any nonempty `A ⊆ α` and `1 ≤ p`, the difference of averages
on `A` of two functions is bounded by `(|α| / |A|) ^ (1 / p)` times the `L^p` norm of their
difference. -/
theorem abs_expect_sub_le_lpNorm_mul_rpow {A : Finset α} (hA : A.Nonempty) (g₁ g₂ : α → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    |𝔼 a ∈ A, g₁ a - 𝔼 a ∈ A, g₂ a| ≤
      ((Fintype.card α : ℝ) / (A.card : ℝ)) ^ (1 / p) * lpNorm p (fun y => g₁ y - g₂ y) := by
  classical
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have : Nonempty α := ⟨hA.choose⟩
  have hα_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rcases hp.eq_or_lt with rfl | hp_gt1
  · rw [div_one, Real.rpow_one, lpNorm_one, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le A _).trans ?_
    rw [Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    have hsum : ∑ a ∈ A, |g₁ a - g₂ a| ≤ ∑ y : α, |g₁ y - g₂ y| :=
      sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => abs_nonneg _
    calc (∑ a ∈ A, |g₁ a - g₂ a|) / (A.card : ℝ)
        ≤ (∑ y : α, |g₁ y - g₂ y|) / (A.card : ℝ) := div_le_div_of_nonneg_right hsum hA_pos.le
      _ = (Fintype.card α : ℝ) / (A.card : ℝ) *
            ((∑ y : α, |g₁ y - g₂ y|) / (Fintype.card α : ℝ)) := by
          field_simp [hA_pos.ne', hα_pos.ne']
  set r : ℝ := (Fintype.card α : ℝ) / (A.card : ℝ)
  set ind : α → ℝ := (A : Set α).indicator 1
  have hind (y : α) : ind y = if y ∈ A then (1 : ℝ) else 0 := by
    simp only [ind, Set.indicator_apply, Pi.one_apply, mem_coe]
  set μ : α → ℝ := fun y => r * ind y
  have hrewrite : 𝔼 a ∈ A, g₁ a - 𝔼 a ∈ A, g₂ a = 𝔼 y : α, (g₁ y - g₂ y) * μ y := by
    rw [← Finset.expect_sub_distrib, Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    have hsum : ∑ y : α, (g₁ y - g₂ y) * μ y = r * ∑ a ∈ A, (g₁ a - g₂ a) := by
      simp only [μ, hind, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsum]
    dsimp only [r]
    field_simp [hA_pos.ne', hα_pos.ne']
  have hpq : p.HolderConjugate (Real.conjExponent p) := .conjExponent hp_gt1
  set q := Real.conjExponent p
  have hμ_norm : lpNorm q μ = r ^ (1 / p) := by
    rw [lpNorm_const_mul hpq.symm.pos.ne', abs_of_nonneg (by positivity),
      lpNorm_indicator_one hpq.symm.pos.ne']
    have hind_avg : 𝔼 y : α, (A : Set α).indicator (1 : α → ℝ) y = r⁻¹ := by
      have hboole := Fintype.expect_boole_mem (𝕜 := ℝ) A
      rw [nnratCast_dens] at hboole
      simpa only [r, inv_div, ← hind] using hboole
    rw [hind_avg, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    conv_lhs => arg 1; rw [← Real.rpow_one r]
    rw [← Real.rpow_add (by positivity : 0 < r)]
    congr 1
    have h1 : p⁻¹ + q⁻¹ = 1 := by simpa only [one_div, inv_one] using hpq.one_div_add_one_div
    rw [one_div]
    linarith only [h1]
  have hhold : |𝔼 y : α, (g₁ y - g₂ y) * μ y| ≤ lpNorm p (fun y => g₁ y - g₂ y) * lpNorm q μ :=
    (Finset.abs_expect_le Finset.univ _).trans <| by
      simpa only [lpNorm, abs_mul, one_div] using
        Fintype.expect_mul_le_rpow_mul_rpow (fun y => abs_nonneg (g₁ y - g₂ y))
          (fun y => abs_nonneg (μ y)) hpq
  rw [hrewrite, mul_comm]
  exact hhold.trans_eq (by rw [hμ_norm])

end Cslib
