/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Real
public import CslibFrontier.Foundations.MeasureTheory.Integral.Hellinger
import CslibFrontier.Tactic.RealLog

/-!
# Hellinger affinity of densities and Le Cam's inequality

For two probability densities `f` and `g` with respect to a measure `ρ`, the *Hellinger affinity*
(Bhattacharyya coefficient) is `B = ∫ √f √g dρ`; the squared Hellinger distance in the convention
of [Tsybakov2009] (Definition 2.3, Eq. (2.12), p. 83) is `H² = ∫ (√f - √g)² dρ = 2 (1 - B)`
(property (iii), p. 83).

This file proves the steps that the trace bounds of `Probability/DitherMixture` and
`Probability/BooleanMasking` need, for measures given by explicit real densities. It is not a
general theory of Hellinger distance for measures, and it does not state the cited results in
full:

* **An advantage bound from the affinity**
  (`Cslib.Probability.abs_measureReal_withDensity_sub_le`): every measurable set `A` has
  `|P A - Q A| ≤ √(1 - B²)`. This is a step after [Tsybakov2009], Lemma 2.3, Eq. (2.17), p. 86,
  for explicit densities: only the upper bound `V ≤ H √(1 - H² / 4)`, rewritten with
  `H² = 2 (1 - B)`; the lower bound of that lemma is not proved. The proof writes
  `P A - Q A = ∫ (1_A - 1/2) (f - g)` and applies the Cauchy–Schwarz inequality to
  `((1_A - 1/2) (√f - √g)) · (√f + √g)`.
* **The Gaussian affinity** (`Cslib.Probability.integral_sqrt_gaussianPDFReal_mul_sqrt`): for two
  Gaussian densities of equal variance `v`, `B = exp (-(m₀ - m₁)² / (8 v))`, by completing the
  square pointwise; and its product form over independent coordinates
  (`Cslib.Probability.integral_sqrt_prod_gaussianPDFReal_mul_sqrt`). These are proved here, not
  taken from a source.
* **Affinities of product densities** (`Cslib.Probability.integral_sqrt_prod_mul_sqrt_prod`): the
  affinity of product densities is the product of the affinities, a step after [Tsybakov2009],
  property (iv), p. 83, for densities with respect to a product measure.

## Main results

* `Cslib.Probability.integrable_sqrt_mul_sqrt`: `√f √g` is integrable.
* `Cslib.Probability.abs_measureReal_withDensity_sub_le`: the advantage bound (upper bound of
  Le Cam's inequality, explicit densities).
* `Cslib.Probability.integral_sqrt_gaussianPDFReal_mul_sqrt`,
  `Cslib.Probability.integral_sqrt_prod_gaussianPDFReal_mul_sqrt`: Gaussian affinities.
* `Cslib.Probability.integral_sqrt_prod_mul_sqrt_prod`: affinities of product densities.
* `Cslib.Probability.abs_measureReal_pi_withDensity_sub_le_of_affinity`,
  `Cslib.Probability.abs_measureReal_pi_withDensity_sub_le_sqrt`: `N` traces from per-trace
  affinities.

## References

* [A. B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009], §2.4: Definition
  2.3 and properties (iii)–(iv), p. 83; Lemma 2.3, Eq. (2.17), p. 86.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} {f g : X → ℝ}

/-- **An advantage bound from the Hellinger affinity**, for explicit probability densities. If
`f, g ≥ 0` are integrable with `∫ f = ∫ g = 1`, every measurable set `A` has
`|P A - Q A| ≤ √(1 - B²)` for the laws `P`, `Q` with densities `f`, `g` and the affinity
`B = ∫ √f √g`. A step after [Tsybakov2009], Lemma 2.3, Eq. (2.17), p. 86: only its upper bound,
rewritten with `H² = 2 (1 - B)`, and only for measures with explicit densities. -/
theorem abs_measureReal_withDensity_sub_le (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hf : Integrable f ρ)
    (hg : Integrable g ρ) (hf1 : ∫ x, f x ∂ρ = 1) (hg1 : ∫ x, g x ∂ρ = 1) {A : Set X}
    (hA : MeasurableSet A) :
    |(ρ.withDensity fun x => ENNReal.ofReal (f x)).real A -
        (ρ.withDensity fun x => ENNReal.ofReal (g x)).real A| ≤
      √(1 - (∫ x, √(f x) * √(g x) ∂ρ) ^ 2) := by
  have hm (u : X → ℝ) (hu0 : 0 ≤ u) (hu : Integrable u ρ) :
      (ρ.withDensity fun x => ENNReal.ofReal (u x)).real A = ∫ x in A, u x ∂ρ := by
    rw [withDensity_real_apply_eq_integral (hu.aemeasurable.ennreal_ofReal.restrict)
      (ae_of_all _ fun _ _ => ENNReal.ofReal_lt_top) hA.nullMeasurableSet]
    exact setIntegral_congr_fun hA fun x _ => ENNReal.toReal_ofReal (hu0 x)
  rw [hm f hf0 hf, hm g hg0 hg]
  exact Real.abs_le_sqrt (sq_setIntegral_sub_le_of_affinity hf0 hg0 hf1 hg1 hA)

/-- Pointwise, the geometric mean of two Gaussian densities of variance `v` is
`exp (-(m₀ - m₁)² / (8 v))` times the Gaussian density at the midpoint `(m₀ + m₁) / 2`. -/
private theorem sqrt_gaussianPDFReal_mul_sqrt (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    √(gaussianPDFReal m₀ v x) * √(gaussianPDFReal m₁ v x) =
      Real.exp (-(m₀ - m₁) ^ 2 / (8 * v)) * gaussianPDFReal ((m₀ + m₁) / 2) v x := by
  have hv' : (0 : ℝ) < v := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  simp only [gaussianPDFReal]
  real_log

/-- **Hellinger affinity of two Gaussians** of equal variance `v ≠ 0`:
`∫ √φ_{m₀} √φ_{m₁} = exp (-(m₀ - m₁)² / (8 v))`. -/
theorem integral_sqrt_gaussianPDFReal_mul_sqrt (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, √(gaussianPDFReal m₀ v x) * √(gaussianPDFReal m₁ v x) =
      Real.exp (-(m₀ - m₁) ^ 2 / (8 * v)) := by
  simp only [sqrt_gaussianPDFReal_mul_sqrt m₀ m₁ hv, integral_const_mul,
    integral_gaussianPDFReal_eq_one _ hv, mul_one]

/-- **The affinity of product densities.** For product densities on a finite product, the
affinity is the product of the affinities of the factors. A step after [Tsybakov2009],
property (iv), p. 83, for explicit densities with respect to a product measure. -/
theorem integral_sqrt_prod_mul_sqrt_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f g : (i : ι) → E i → ℝ} (hf0 : ∀ i x, 0 ≤ f i x) (hg0 : ∀ i x, 0 ≤ g i x) :
    ∫ x, √(∏ i, f i (x i)) * √(∏ i, g i (x i)) ∂Measure.pi μ =
      ∏ i, ∫ x, √(f i x) * √(g i x) ∂μ i := by
  simp only [Real.sqrt_prod _ fun i _ => hf0 i _, Real.sqrt_prod _ fun i _ => hg0 i _,
    ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (fun i x => √(f i x) * √(g i x))

/-- **Hellinger affinity of two Gaussian vectors** with independent coordinates of variance
`v ≠ 0`: `exp (-‖m₀ - m₁‖² / (8 v))`. -/
theorem integral_sqrt_prod_gaussianPDFReal_mul_sqrt {ι : Type*} [Fintype ι] (m₀ m₁ : ι → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : ι → ℝ, √(∏ k, gaussianPDFReal (m₀ k) v (x k)) *
        √(∏ k, gaussianPDFReal (m₁ k) v (x k)) =
      Real.exp (-(∑ k, (m₀ k - m₁ k) ^ 2) / (8 * v)) := by
  rw [volume_pi, integral_sqrt_prod_mul_sqrt_prod (f := fun k => gaussianPDFReal (m₀ k) v)
    (g := fun k => gaussianPDFReal (m₁ k) v) (fun _ _ => gaussianPDFReal_nonneg _ _ _)
    (fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  simp only [integral_sqrt_gaussianPDFReal_mul_sqrt _ _ hv, ← Real.exp_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib]

/-- **`N` traces from per-trace affinities.** For probability densities `q b j` (`b : Bool`,
`j : Fin N`) on `(E, ρ)`, if every trace has affinity `∫ √(q false j) √(q true j) ≥ 1 - h` with
`h ≤ 1`, every measurable set `A` has `|P₀ A - P₁ A| ≤ √(1 - (1 - h) ^ (2 N))` for the product
laws `Pₓ` with densities `∏ j, q x j (y j)`. The product rule for affinities, then
`Cslib.Probability.abs_measureReal_withDensity_sub_le`. -/
theorem abs_measureReal_pi_withDensity_sub_le_of_affinity {E : Type*} [MeasurableSpace E]
    {ρ : Measure E} [SigmaFinite ρ] {N : ℕ} {q : Bool → Fin N → E → ℝ}
    (hq0 : ∀ x j, 0 ≤ q x j) (hqi : ∀ x j, Integrable (q x j) ρ)
    (hq1 : ∀ x j, ∫ z, q x j z ∂ρ = 1) {h : ℝ} (hh : h ≤ 1)
    (hB : ∀ j, 1 - h ≤ ∫ z, √(q false j z) * √(q true j z) ∂ρ) {A : Set (Fin N → E)}
    (hA : MeasurableSet A) :
    |((Measure.pi fun _ => ρ).withDensity fun y => ENNReal.ofReal (∏ j, q false j (y j))).real A -
        ((Measure.pi fun _ => ρ).withDensity fun y =>
          ENNReal.ofReal (∏ j, q true j (y j))).real A| ≤ √(1 - (1 - h) ^ (2 * N)) := by
  have hP (x : Bool) : (0 ≤ fun y : Fin N → E => ∏ j, q x j (y j)) ∧
      Integrable (fun y : Fin N → E => ∏ j, q x j (y j)) (Measure.pi fun _ => ρ) ∧
      ∫ y, ∏ j, q x j (y j) ∂(Measure.pi fun _ => ρ) = 1 := by
    refine ⟨fun y => Finset.prod_nonneg fun j _ => hq0 x j (y j),
      Integrable.fintype_prod (f := q x) (hqi x), ?_⟩
    rw [integral_fintype_prod_eq_prod (f := q x)]
    simp only [hq1, Finset.prod_const_one]
  obtain ⟨p0, pi0, p1⟩ := hP false
  obtain ⟨p0', pi1, p1'⟩ := hP true
  refine (abs_measureReal_withDensity_sub_le p0 p0' pi0 pi1 p1 p1' hA).trans
    (Real.sqrt_le_sqrt ?_)
  rw [integral_sqrt_prod_mul_sqrt_prod (f := q false) (g := q true) (fun j => hq0 false j)
    (fun j => hq0 true j)]
  have h0 : 0 ≤ 1 - h := by linarith
  have hprod : (1 - h) ^ N ≤ ∏ j, ∫ z, √(q false j z) * √(q true j z) ∂ρ := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => h0) fun j _ => hB j
  have := pow_le_pow_left₀ (pow_nonneg h0 N) hprod 2
  rw [pow_mul']
  linarith

/-- **`N` traces from per-trace affinities, relaxed.** In the setting of
`Cslib.Probability.abs_measureReal_pi_withDensity_sub_le_of_affinity`, without `h ≤ 1`: every
measurable set has `|P₀ A - P₁ A| ≤ √(2 N h)` (Bernoulli's inequality). -/
theorem abs_measureReal_pi_withDensity_sub_le_sqrt {E : Type*} [MeasurableSpace E]
    {ρ : Measure E} [SigmaFinite ρ] {N : ℕ} {q : Bool → Fin N → E → ℝ}
    (hq0 : ∀ x j, 0 ≤ q x j) (hqi : ∀ x j, Integrable (q x j) ρ)
    (hq1 : ∀ x j, ∫ z, q x j z ∂ρ = 1) {h : ℝ}
    (hB : ∀ j, 1 - h ≤ ∫ z, √(q false j z) * √(q true j z) ∂ρ) {A : Set (Fin N → E)}
    (hA : MeasurableSet A) :
    |((Measure.pi fun _ => ρ).withDensity fun y => ENNReal.ofReal (∏ j, q false j (y j))).real A -
        ((Measure.pi fun _ => ρ).withDensity fun y =>
          ENNReal.ofReal (∏ j, q true j (y j))).real A| ≤ √(2 * N * h) := by
  set m := min h 1 with hmdef
  have hB' (j : Fin N) : 1 - m ≤ ∫ z, √(q false j z) * √(q true j z) ∂ρ := by
    rcases le_total h 1 with hh | hh
    · rw [hmdef, min_eq_left hh]
      exact hB j
    · rw [hmdef, min_eq_right hh, sub_self]
      exact integral_nonneg fun z => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (abs_measureReal_pi_withDensity_sub_le_of_affinity hq0 hqi hq1 (min_le_right h 1) hB'
    hA).trans (Real.sqrt_le_sqrt ?_)
  have hb := one_add_mul_le_pow (a := -m) (by linarith [min_le_right h 1]) (2 * N)
  rw [← sub_eq_add_neg, Nat.cast_mul, Nat.cast_ofNat] at hb
  have hmh : (2 * N : ℝ) * m ≤ 2 * N * h :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  linarith

end Cslib.Probability
