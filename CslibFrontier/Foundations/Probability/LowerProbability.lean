/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Lower probabilities and independence

If a distribution is only known to be in a set `D`, the lower probability of an event is the
infimum of its probabilities over `D`. For independent variables whose distributions are known in
this way, the lower probability of a box is the product of the lower probabilities of its sides.

## Main definitions

* `Cslib.Probability.lowerProbability`: the lower probability of an event for a set of measures.

## Main results

* `Cslib.Probability.lowerProbability_pi`: the product rule for boxes.

## Relation to the source

Klir states the product rule for two variables with finitely many values (Equation (4.39)), and for
a proof refers to other work (Note 4.5). The sets of distributions there are all those between given
lower and upper probabilities, and the rule is stated for the given lower probabilities. Here there
are finitely many variables on any measurable spaces, the sets of distributions are arbitrary and
nonempty, the rule is for their lower probabilities, and the sides of the box need not be
measurable.

## References

* [Klir, *Uncertainty and Information: Foundations of Generalized Information Theory*][Klir2006],
  Section 4.3: Equation (4.11), and Section 4.3.7 with Equation (4.39).
-/

public section

namespace Cslib.Probability

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The lower probability of an event for a set `D` of measures: the infimum of its measures
([Klir2006][Klir2006], Equation (4.11)). It is `∞` if `D` is empty. -/
noncomputable def lowerProbability {Ω : Type*} [MeasurableSpace Ω] (D : Set (Measure Ω))
    (S : Set Ω) : ℝ≥0∞ :=
  ⨅ μ ∈ D, μ S

section

variable {Ω : Type*} [MeasurableSpace Ω] {D : Set (Measure Ω)} {S T : Set Ω}

theorem le_lowerProbability_iff {p : ℝ≥0∞} : p ≤ lowerProbability D S ↔ ∀ μ ∈ D, p ≤ μ S :=
  le_iInf₂_iff

theorem lowerProbability_mono (h : S ⊆ T) : lowerProbability D S ≤ lowerProbability D T :=
  iInf₂_mono fun _ _ => measure_mono h

end

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {D : ∀ i, Set (Measure (X i))}

/-- The product of the lower probabilities of the sides of a box is at most the lower probability of
the box for independent variables. The sets of distributions may be empty. -/
theorem prod_lowerProbability_le (hD : ∀ i, ∀ μ ∈ D i, IsProbabilityMeasure μ)
    (s : ∀ i, Set (X i)) :
    ∏ i, lowerProbability (D i) (s i) ≤ lowerProbability (Measure.pi '' univ.pi D) (univ.pi s) := by
  rw [le_lowerProbability_iff]
  rintro _ ⟨ν, hν, rfl⟩
  have (i : ι) : IsProbabilityMeasure (ν i) := hD i _ (hν i (mem_univ i))
  rw [Measure.pi_pi]
  exact Finset.prod_le_prod fun i _ => le_lowerProbability_iff.mp le_rfl _ (hν i (mem_univ i))

/-- **Product rule for lower probabilities** ([Klir2006][Klir2006], Equation (4.39)): for
independent variables whose distributions are in given nonempty sets, the lower probability of a box
is the product of the lower probabilities of its sides. -/
theorem lowerProbability_pi (hD : ∀ i, ∀ μ ∈ D i, IsProbabilityMeasure μ)
    (hne : ∀ i, (D i).Nonempty) (s : ∀ i, Set (X i)) :
    lowerProbability (Measure.pi '' univ.pi D) (univ.pi s) =
      ∏ i, lowerProbability (D i) (s i) := by
  refine le_antisymm ?_ (prod_lowerProbability_le hD s)
  have h (i : ι) : ∃ ν : ℕ → Measure (X i), (∀ n, ν n ∈ D i) ∧
      Tendsto (fun n => ν n (s i)) atTop (𝓝 (lowerProbability (D i) (s i))) := by
    obtain ⟨u, -, hu, hmem⟩ :=
      exists_seq_tendsto_sInf ((hne i).image fun μ => μ (s i)) (OrderBot.bddBelow _)
    choose ν hν hνu using hmem
    refine ⟨ν, hν, ?_⟩
    simpa only [hνu, lowerProbability, sInf_image] using hu
  choose ν hν hlim using h
  have hprob (n : ℕ) (i : ι) : IsProbabilityMeasure (ν i n) := hD i _ (hν i n)
  have hfin (i : ι) : lowerProbability (D i) (s i) ≠ ∞ := by
    have := hprob 0 i
    exact ne_top_of_le_ne_top (measure_ne_top (ν i 0) (s i))
      (le_lowerProbability_iff.mp le_rfl _ (hν i 0))
  refine ge_of_tendsto' (ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ => hlim i)
    fun i _ => hfin i) fun n => ?_
  rw [← Measure.pi_pi]
  exact le_lowerProbability_iff.mp le_rfl _ (mem_image_of_mem _ fun i _ => hν i n)

end Cslib.Probability
