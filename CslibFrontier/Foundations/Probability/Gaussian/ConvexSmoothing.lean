/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.ConvexCutoff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.ConvexBoundary
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Smoothing a comparison on convex sets

To compare a finite measure with a standard Gaussian on every convex event,
it suffices to compare expectations of the quadratic cutoffs of closed convex
sets at one positive width. The error increases by at most `7 d^(1/4)` times
the width. Conversely, comparison on closed convex sets bounds the cutoff
error with no loss, by integration over the upper levels.

[Bentkus, Lemma 2.1, p. 402][Bentkus2004] compares two random vectors on classes
of sets stable under outer and inner enlargements. Here the reference law is
standard Gaussian and we test only closed convex sets with a specific cutoff.
The other measure need only be finite. The conclusion uses outer measure even
for a nonmeasurable convex set.

This gives a smoothing step towards [O'Donnell, Theorem 5.38][ODonnell2014].
Applying it to independent sums requires a separate bound on the cutoff integrals.
-/

public section

open MeasureTheory ProbabilityTheory Real Module Set Metric

namespace Cslib.ForMathlib.ProbabilityTheory

section Levels

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {δ : ℝ}

/-- A uniform comparison on the positive upper levels of a unit-interval-valued
test transfers to its expectations under arbitrary finite measures. -/
private theorem abs_integral_sub_le_of_superlevels {f : X → ℝ} (hμ : AEMeasurable f μ)
    (hν : AEMeasurable f ν) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, |μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| ≤ δ) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ δ := by
  have hi (P : Measure X) [IsFiniteMeasure P] :
      IntegrableOn (fun t => P.real {x | t ≤ f x}) (Ioc (0 : ℝ) 1) := by
    have hm : Antitone (fun t => P.real {x | t ≤ f x}) :=
      fun _ _ hle => measureReal_mono fun _ hx => hle.trans hx
    exact ((hm.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have he (P : Measure X) [IsFiniteMeasure P] (hp : AEMeasurable f P) :
      ∫ x, f x ∂P = ∫ t in Ioc (0 : ℝ) 1, P.real {x | t ≤ f x} :=
    (Integrable.of_mem_Icc 0 1 hp (.of_forall hb)).integral_eq_integral_Ioc_meas_le
      (.of_forall fun x => (hb x).1) (.of_forall fun x => (hb x).2)
  rw [he μ hμ, he ν hν, ← integral_sub (hi μ) (hi ν), ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := δ) (by finiteness) ?_).trans_eq ?_
  · intro t ht
    exact (Real.norm_eq_abs _).trans_le (h t ht)
  · simp [Real.volume_real_Ioc]

end Levels

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {ε δ : ℝ}

private theorem convex_core (hK : Convex ℝ K) (ε : ℝ) :
    Convex ℝ (thickening ε Kᶜ)ᶜ := by
  have hmem (x : E) : x ∈ (thickening ε Kᶜ)ᶜ ↔ ∀ z : E, ‖z‖ < ε → x + z ∈ K := by
    constructor
    · intro hx z hz
      by_contra hn
      exact hx (mem_thickening_iff.mpr ⟨x + z, hn, by simpa using hz⟩)
    · intro hx h
      obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp h
      rw [dist_comm, dist_eq_norm] at hxy
      exact hy (by simpa using hx (y - x) hxy)
  intro x hx y hy a b ha hb hab
  apply (hmem _).mpr
  intro z hz
  have ht := hK ((hmem x).mp hx z hz) ((hmem y).mp hy z hz) ha hb hab
  rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at ht

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ ν : Measure E}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Closed convex tests dominate the quadratic cutoffs at every width.
The measurable space need only contain the open sets. -/
theorem abs_integral_convexCutoff_sub_le (hK : Convex ℝ K) (ε : ℝ)
    (h : ∀ s : Set E, IsClosed s → Convex ℝ s → |μ.real s - ν.real s| ≤ δ) :
    |(∫ x, convexCutoff ε K x ∂μ) - ∫ x, convexCutoff ε K x ∂ν| ≤ δ := by
  have hc := (lipschitzWith_convexCutoff ε K).continuous
  exact abs_integral_sub_le_of_superlevels hc.aemeasurable hc.aemeasurable
    (convexCutoff_mem_Icc ε K) fun t _ =>
      h _ (isClosed_le continuous_const hc) (convex_superlevel_convexCutoff hK ε t)

omit [NormedSpace ℝ E] in
private theorem cutoff_bounds (μ : Measure E) [IsFiniteMeasure μ] (hε : 0 < ε)
    (hK : IsClosed K) :
    μ.real K ≤ ∫ x, convexCutoff ε K x ∂μ ∧
    (∫ x, convexCutoff ε K x ∂μ) ≤ μ.real (thickening ε K) := by
  have hi : Integrable (convexCutoff ε K) μ := Integrable.of_mem_Icc 0 1
    (lipschitzWith_convexCutoff ε K).continuous.aemeasurable (.of_forall (convexCutoff_mem_Icc ε K))
  rw [← integral_indicator_one hK.measurableSet,
    ← integral_indicator_one isOpen_thickening.measurableSet]
  constructor
  · refine integral_mono ((integrable_const _).indicator hK.measurableSet) hi fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, convexCutoff_eq_one hε hx]
      exact le_rfl
    · rw [indicator_of_notMem hx]
      exact (convexCutoff_mem_Icc ε K x).1
  · refine integral_mono hi ((integrable_const _).indicator isOpen_thickening.measurableSet)
      fun x => ?_
    by_cases hx : x ∈ thickening ε K
    · rw [indicator_of_mem hx]
      exact (convexCutoff_mem_Icc ε K x).2
    · rw [indicator_of_notMem hx, convexCutoff_eq_zero hx]

end Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] {ε δ : ℝ}

/-- **Gaussian smoothing inequality for convex sets**. To compare a finite measure
to the standard Gaussian, it suffices to test the quadratic cutoffs of closed
convex sets at one fixed positive width. No regularity of the target set is needed
beyond convexity. The two one-sided boundary estimates give the same error. -/
theorem abs_measureReal_sub_stdGaussian_le_of_convexCutoff (hε : 0 < ε)
    (h : ∀ s : Set E, IsClosed s → Convex ℝ s →
      |(∫ x, convexCutoff ε s x ∂μ) - ∫ x, convexCutoff ε s x ∂stdGaussian E| ≤ δ)
    {K : Set E} (hK : Convex ℝ K) :
    |μ.real K - (stdGaussian E).real K| ≤ δ + 7 * √(√(finrank ℝ E)) * ε := by
  let G := stdGaussian E
  have ht (s : Set E) (hc : IsClosed s) (hs : Convex ℝ s) :
      μ.real s ≤ G.real (thickening ε s) + δ ∧
      G.real s ≤ μ.real (thickening ε s) + δ := by
    have h₁ := cutoff_bounds μ hε hc
    have h₂ := cutoff_bounds G hε hc
    have h₃ := abs_sub_le_iff.mp (h s hc hs)
    unfold G at *
    constructor <;> linarith
  rw [abs_sub_le_iff]
  constructor
  · have hout := (ht (closure K) isClosed_closure hK.closure).1
    rw [thickening_closure] at hout
    have hsub : thickening ε K ⊆ K ∪ (cthickening ε K ∩ cthickening 0 Kᶜ) := by
      intro x hx
      by_cases hxK : x ∈ K
      · exact Or.inl hxK
      · exact Or.inr ⟨thickening_subset_cthickening _ _ hx, self_subset_cthickening _ hxK⟩
    have hm := (measureReal_mono (μ := G) hsub).trans (measureReal_union_le _ _)
    have hb := measureReal_stdGaussian_cthickening_inter_compl_le hK hε.le le_rfl
    rw [add_zero] at hb
    unfold G at *
    linarith [measureReal_mono (μ := μ) (subset_closure (s := K))]
  · let A := (thickening ε Kᶜ)ᶜ
    have hin := (ht A isOpen_thickening.isClosed_compl (convex_core hK ε)).2
    have hsub : thickening ε A ⊆ K := by
      simpa only [A, compl_compl] using thickening_compl_thickening_self_subset_compl ε Kᶜ
    have hcover : K ⊆ A ∪ (cthickening 0 K ∩ cthickening ε Kᶜ) := by
      intro x hx
      by_cases hxA : x ∈ thickening ε Kᶜ
      · exact Or.inr ⟨self_subset_cthickening _ hx, thickening_subset_cthickening _ _ hxA⟩
      · exact Or.inl hxA
    have hm := (measureReal_mono (μ := G) hcover).trans (measureReal_union_le _ _)
    have hb := measureReal_stdGaussian_cthickening_inter_compl_le hK le_rfl hε.le
    rw [zero_add] at hb
    unfold G at *
    linarith [measureReal_mono (μ := μ) hsub]

-- The scaled Gaussian has mass gap 1/4 on the whole line. At width 1/28 the
-- two transfers together give a bound of 1/2 on every convex event.
private example {K : Set ℝ} (hK : Convex ℝ K) :
    |((3 / 4 : NNReal) • stdGaussian ℝ).real K - (stdGaussian ℝ).real K| ≤ 1 / 2 := by
  have hgap (s : Set ℝ) :
      |((3 / 4 : NNReal) • stdGaussian ℝ).real s - (stdGaussian ℝ).real s| ≤ 1 / 4 := by
    rw [measureReal_nnreal_smul_apply, abs_le]
    norm_num
    constructor <;> linarith [measureReal_le_one (μ := stdGaussian ℝ) (s := s),
      measureReal_nonneg (μ := stdGaussian ℝ) (s := s)]
  refine (abs_measureReal_sub_stdGaussian_le_of_convexCutoff
    (by norm_num : (0 : ℝ) < 1 / 28) (δ := 1 / 4) (fun s _ hs =>
      abs_integral_convexCutoff_sub_le hs _ fun t _ _ => hgap t) hK).trans ?_
  norm_num

end Cslib.ForMathlib.ProbabilityTheory
