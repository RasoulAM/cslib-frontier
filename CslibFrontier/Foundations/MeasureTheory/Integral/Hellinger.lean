/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import Mathlib.Tactic.Linarith

/-!
# Set integrals and Hellinger affinity

For two probability densities, the square of the mass difference on a measurable
event is bounded by one minus the squared affinity. This is the upper bound of
[Tsybakov2009], Lemma 2.3, Eq. (2.17), p. 86, for explicit densities. Apply
Cauchy–Schwarz to the sum and difference of their square roots after centering
the event indicator at one half.
-/

public section

namespace Cslib.Probability

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} {f g : X → ℝ}

/-- The product `√f √g` of the square roots of two nonnegative integrable functions is
integrable, being at most `(f + g) / 2`. -/
theorem integrable_sqrt_mul_sqrt (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hf : Integrable f ρ)
    (hg : Integrable g ρ) : Integrable (fun x => √(f x) * √(g x)) ρ := by
  refine ((hf.add hg).div_const 2).mono'
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hf.1).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hg.1)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have := two_mul_le_add_sq √(f x) √(g x)
  rw [Real.sq_sqrt (hf0 x), Real.sq_sqrt (hg0 x)] at this
  simp only [Pi.add_apply]
  linarith

/-- The squared difference of the masses of a measurable set under two probability
densities is at most one minus the square of their Hellinger affinity. -/
theorem sq_setIntegral_sub_le_of_affinity (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf1 : ∫ x, f x ∂ρ = 1) (hg1 : ∫ x, g x ∂ρ = 1) {A : Set X}
    (hA : MeasurableSet A) :
    ((∫ x in A, f x ∂ρ) - (∫ x in A, g x ∂ρ)) ^ 2 ≤
      1 - (∫ x, √(f x) * √(g x) ∂ρ) ^ 2 := by
  have hf := Integrable.of_integral_ne_zero (hf1.trans_ne one_ne_zero)
  have hg := Integrable.of_integral_ne_zero (hg1.trans_ne one_ne_zero)
  set s : X → ℝ := fun x => A.indicator (fun _ => (1 : ℝ)) x - 1 / 2
  have hs2 (x : X) : s x ^ 2 = 1 / 4 := by
    by_cases hx : x ∈ A <;> simp [s, hx] <;> norm_num
  have hB := integrable_sqrt_mul_sqrt hf0 hg0 hf hg
  have hsq (x : X) : √(f x) ^ 2 = f x := Real.sq_sqrt (hf0 x)
  have hsq' (x : X) : √(g x) ^ 2 = g x := Real.sq_sqrt (hg0 x)
  -- the three integrands of the Cauchy–Schwarz inequality, written through `f`, `g`, `√f √g`
  have hu (x : X) : (s x * (√(f x) - √(g x))) ^ 2 =
      (f x + g x - 2 * (√(f x) * √(g x))) / 4 := by
    rw [mul_pow, hs2]; nlinarith [hsq x, hsq' x]
  have hw (x : X) : (√(f x) + √(g x)) ^ 2 = f x + g x + 2 * (√(f x) * √(g x)) := by
    nlinarith [hsq x, hsq' x]
  have huw (x : X) : s x * (√(f x) - √(g x)) * (√(f x) + √(g x)) =
      A.indicator (fun y => f y - g y) x - (f x - g x) / 2 := by
    have : (√(f x) - √(g x)) * (√(f x) + √(g x)) = f x - g x := by nlinarith [hsq x, hsq' x]
    by_cases hx : x ∈ A <;> simp only [s, hx, Set.indicator_of_mem, Set.indicator_of_notMem,
      not_false_eq_true, mul_assoc, this] <;> ring
  have hI1 : Integrable (fun x => f x + g x - 2 * (√(f x) * √(g x))) ρ :=
    (hf.add hg).sub (hB.const_mul 2)
  have hI2 : Integrable (fun x => f x + g x + 2 * (√(f x) * √(g x))) ρ :=
    (hf.add hg).add (hB.const_mul 2)
  have hI3 : Integrable (fun x => A.indicator (fun y => f y - g y) x - (f x - g x) / 2) ρ :=
    ((hf.sub hg).indicator hA).sub ((hf.sub hg).div_const 2)
  have hcs := sq_integral_mul_le (P := ρ) (f := fun x => s x * (√(f x) - √(g x)))
    (g := fun x => √(f x) + √(g x)) (by simpa only [hu] using hI1.div_const 4)
    (by simpa only [hw] using hI2) (by simpa only [huw] using hI3)
  simp only [hu, hw, huw] at hcs
  have hfg : Integrable (fun x => f x - g x) ρ := hf.sub hg
  have hfg' : Integrable (fun x => f x + g x) ρ := hf.add hg
  have e1 : ∫ x, (A.indicator (fun y => f y - g y) x - (f x - g x) / 2) ∂ρ =
      (∫ x in A, f x ∂ρ) - ∫ x in A, g x ∂ρ := by
    rw [integral_sub (hfg.indicator hA) (hfg.div_const 2), integral_indicator hA,
      integral_sub hf.integrableOn hg.integrableOn, integral_div, integral_sub hf hg, hf1, hg1]
    ring
  have e2 : ∫ x, (f x + g x - 2 * (√(f x) * √(g x))) / 4 ∂ρ =
      (2 - 2 * ∫ x, √(f x) * √(g x) ∂ρ) / 4 := by
    rw [integral_div, integral_sub hfg' (hB.const_mul 2), integral_add hf hg,
      integral_const_mul, hf1, hg1]
    ring
  have e3 : ∫ x, (f x + g x + 2 * (√(f x) * √(g x))) ∂ρ = 2 + 2 * ∫ x, √(f x) * √(g x) ∂ρ := by
    rw [integral_add hfg' (hB.const_mul 2), integral_add hf hg, integral_const_mul, hf1,
      hg1]
    ring
  rw [e1, e2, e3] at hcs
  linarith

end Cslib.Probability
