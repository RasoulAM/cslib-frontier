/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# The conditional expectation given a variable with countably many values

## Main results

* `Cslib.Probability.condExp_comap_ae_eq`: the conditional expectation given a variable with
  countably many values is the average over its fibers.
-/

public section

open MeasureTheory Filter

namespace Cslib.Probability

variable {Ω ι E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

/-- **Conditioning on a countable observation.** The conditional expectation of `X` given a
variable `I` with countably many values is, almost everywhere, the average of `X` over the fiber of
`I` through the point. The average over a fiber of measure zero is zero. -/
theorem condExp_comap_ae_eq {X : Ω → E} {I : Ω → ι} (hX : Integrable X μ) (hI : Measurable I) :
    μ[X | MeasurableSpace.comap I inferInstance] =ᵐ[μ] fun ω => ⨍ x in I ⁻¹' {I ω}, X x ∂μ := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · exact .of_forall fun ω => isEmptyElim ω
  obtain ⟨g, -, hg⟩ := StronglyMeasurable.exists_eq_measurable_comp (f := I)
    (stronglyMeasurable_condExp (f := X) (μ := μ) (m := MeasurableSpace.comap I inferInstance))
  have key : ∀ i, μ (I ⁻¹' {i}) ≠ 0 → g i = ⨍ x in I ⁻¹' {i}, X x ∂μ := fun i hi => by
    have h := setIntegral_condExp hI.comap_le hX (s := I ⁻¹' {i}) ⟨{i}, .singleton i, rfl⟩
    rw [hg, setIntegral_congr_fun (g := fun _ => g i) (hI (.singleton i))
      (fun ω hω => by simp_all), setIntegral_const] at h
    rw [setAverage_eq, ← h, smul_smul, inv_mul_cancel₀, one_smul]
    exact (measureReal_ne_zero_iff).2 hi
  have : ∀ᵐ ω ∂μ, μ (I ⁻¹' {I ω}) ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    refine measure_mono_null (t := ⋃ i ∈ {i | μ (I ⁻¹' {i}) = 0}, I ⁻¹' {i})
      (fun ω hω => by simpa using hω) ?_
    exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun i hi => hi
  filter_upwards [this] with ω hω
  rw [hg]
  exact key _ hω

end Cslib.Probability
