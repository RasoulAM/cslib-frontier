/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SufficientStatistic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Posterior
import CslibFrontier.Probability.Divergence.Mixture

/-!
# Sufficient statistics for testing two laws

Under absolute continuity of the outputs, either reverse channel can be
compared on observations drawn under the first law. Without that hypothesis
the reverse channel of the second law can be arbitrary on a set of positive
probability under the first.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 55, Example 3.9.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X T : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace T] (P : Bool → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (K : Kernel X T) [IsMarkovKernel K]

/-- The reverse conditional divergence detects sufficiency whenever the
first output law is absolutely continuous with respect to the second. -/
theorem isSufficientStatistic_iff_posterior_klDiv [Nonempty X]
    (h : K ∘ₘ P false ≪ K ∘ₘ P true) :
    IsSufficientStatistic P K ↔
      (∫⁻ t, klDiv ((K†(P false)) t) ((K†(P true)) t) ∂(K ∘ₘ P false)) = 0 := by
  rw [← klDiv_compProd_right_eq_lintegral, klDiv_eq_zero_iff,
    compProd_posterior_eq_map_swap]
  constructor
  · rintro ⟨R, hR, hr⟩
    rw [← hr false]
    exact Measure.compProd_congr (h.ae_le (ae_eq_posterior_of_compProd_eq (hr true)))
  intro he
  refine ⟨K†(P true), inferInstance, ?_⟩
  rintro (_ | _)
  · exact he.symm
  exact compProd_posterior_eq_map_swap

/-- In binary testing, data processing preserves KL exactly for a sufficient
statistic or an infinite output divergence. -/
theorem klDiv_comp_eq_iff_sufficient :
    klDiv (K ∘ₘ P false) (K ∘ₘ P true) = klDiv (P false) (P true) ↔
      klDiv (K ∘ₘ P false) (K ∘ₘ P true) = ⊤ ∨ IsSufficientStatistic P K := by
  have := nonempty_of_isProbabilityMeasure (P false)
  rw [klDiv_comp_right_eq_iff _ _ K (K†(P false)) (K†(P true))
    compProd_posterior_eq_map_swap.symm compProd_posterior_eq_map_swap.symm]
  by_cases h : klDiv (K ∘ₘ P false) (K ∘ₘ P true) = ⊤
  · simp [h]
  rw [isSufficientStatistic_iff_posterior_klDiv P K (klDiv_ne_top_iff.mp h).1]

-- Example 3.9, first assertion. The identity statistic is sufficient. Under
-- the true point mass a constant reverse kernel is valid, but it gives the
-- wrong answer on the false point mass, where its value is unconstrained.
private example :
    let P := fun b : Bool => Measure.dirac b
    let K : Kernel Bool Bool := Kernel.id
    IsSufficientStatistic P K ∧
      ∃ (R : Bool → Kernel Bool Bool) (_ : ∀ b, IsMarkovKernel (R b)),
        (∀ b, (K ∘ₘ P b) ⊗ₘ R b = (P b ⊗ₘ K).map Prod.swap) ∧
        (∫⁻ t, klDiv (R false t) (R true t) ∂(K ∘ₘ P false)) ≠ 0 := by
  intro P K
  refine ⟨isSufficientStatistic_of_embedding P MeasurableEmbedding.id,
    fun b => Kernel.const Bool (P b), fun _ => inferInstance, ?_, ?_⟩
  · intro b
    simp [P, K, Measure.dirac_compProd, Kernel.id_apply, Measure.map_dirac,
      Measure.dirac_prod_dirac]
  · simp [P, K, klDiv_eq_zero_iff, dirac_eq_dirac_iff]

end Cslib.Probability
