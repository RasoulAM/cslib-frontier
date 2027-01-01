/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import CslibFrontier.Probability.Divergence.Chain
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.Divergence.Product
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Projecting a joint law onto product measures

For a product reference, each marginal mismatch adds its own divergence
to mutual information. The marginals therefore minimize divergence. At
infinite information every product law attains the same infinite value.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, pp. 67–69,
  Theorem 4.1, Corollary 4.2 and Theorem 4.3. See also Theorem 3.2(a), p. 42.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]

/-- The golden formula (4.2) in joint-law form. The conditional divergence
is taken relative to the first marginal times an arbitrary output law. -/
theorem klDiv_fst_prod_eq_measureMutualInfo_add :
    klDiv P (P.fst.prod ν) = measureMutualInfo P + klDiv P.snd ν := by
  have he (R : Measure Y) [IsProbabilityMeasure R] :
      klDiv (P.map Prod.swap) (R.prod P.fst) = klDiv P (P.fst.prod R) := by
    rw [← Measure.prod_swap]
    exact klDiv_map_measurableEmbedding MeasurableEquiv.prodComm.measurableEmbedding P _
  have h := klDiv_prod_eq_add_fst (P.map Prod.swap) ν P.fst
  rw [Measure.fst_map_swap, he, he, add_comm] at h
  exact h

/-- Splitting off both marginal mismatches requires no disintegration. -/
theorem klDiv_prod_eq_measureMutualInfo_add :
    klDiv P (μ.prod ν) = measureMutualInfo P + (klDiv P.fst μ + klDiv P.snd ν) := by
  rw [klDiv_prod_eq_add_fst, klDiv_fst_prod_eq_measureMutualInfo_add, add_left_comm]

/-- Theorem 4.3. The product of the marginals is optimal. -/
theorem isLeast_klDiv_prod :
    IsLeast {d | ∃ (Q : Measure X) (R : Measure Y), IsProbabilityMeasure Q ∧
      IsProbabilityMeasure R ∧ d = klDiv P (Q.prod R)} (measureMutualInfo P) := by
  refine ⟨⟨P.fst, P.snd, inferInstance, inferInstance, rfl⟩, ?_⟩
  rintro _ ⟨Q, R, hQ, hR, rfl⟩
  rw [klDiv_prod_eq_measureMutualInfo_add]
  exact le_self_add

private lemma add_eq_self_iff (a b : ℝ≥0∞) : a + b = a ↔ a = ⊤ ∨ b = 0 := by
  by_cases h : a = ⊤
  · simp [h]
  simpa only [add_zero, h, false_or] using (ENNReal.add_right_inj h (b := b) (c := 0))

/-- Corrected uniqueness in Theorem 4.3. If information is infinite,
every pair minimizes. Otherwise only the two marginals do. -/
theorem klDiv_prod_eq_measureMutualInfo_iff :
    klDiv P (μ.prod ν) = measureMutualInfo P ↔
      measureMutualInfo P = ⊤ ∨ P.fst = μ ∧ P.snd = ν := by
  rw [klDiv_prod_eq_measureMutualInfo_add, add_eq_self_iff, add_eq_zero,
    klDiv_eq_zero_iff, klDiv_eq_zero_iff]

variable [MeasurableSpace.CountableOrCountablyGenerated X Y]
  (κ : Kernel X Y) [IsMarkovKernel κ]

/-- Theorem 4.1 for a channel, with conditional divergence expressed as
an average. Countable input or countably generated output suffices for
the kernel integral identity. -/
theorem lintegral_klDiv_eq_measureMutualInfo_add :
    (∫⁻ x, klDiv (κ x) ν ∂μ) =
      measureMutualInfo (μ ⊗ₘ κ) + klDiv (κ ∘ₘ μ) ν := by
  have h := klDiv_fst_prod_eq_measureMutualInfo_add (μ ⊗ₘ κ) ν
  rw [Measure.fst_compProd, Measure.snd_compProd, ← Measure.compProd_const,
    klDiv_compProd_right_eq_lintegral] at h
  exact h

/-- Mutual information of a channel is its average divergence from its output mixture. -/
theorem measureMutualInfo_compProd_eq_lintegral :
    measureMutualInfo (μ ⊗ₘ κ) = ∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ := by
  rw [lintegral_klDiv_eq_measureMutualInfo_add, klDiv_self, add_zero]

omit [MeasurableSpace.CountableOrCountablyGenerated X Y] in
/-- Disintegrating over the first coordinate expresses mutual information as
the mean divergence from the second marginal. -/
theorem measureMutualInfo_eq_lintegral [StandardBorelSpace Y] [Nonempty Y] :
    measureMutualInfo P = ∫⁻ x, klDiv (P.condKernel x) P.snd ∂P.fst := by
  have h := measureMutualInfo_compProd_eq_lintegral P.fst P.condKernel
  rw [← Measure.snd_compProd, Measure.disintegrate] at h
  exact h

/-- Equation (4.3) permits subtraction when the output mismatch is finite. -/
theorem measureMutualInfo_eq_lintegral_klDiv_sub (h : klDiv (κ ∘ₘ μ) ν ≠ ⊤) :
    measureMutualInfo (μ ⊗ₘ κ) =
      (∫⁻ x, klDiv (κ x) ν ∂μ) - klDiv (κ ∘ₘ μ) ν := by
  rw [lintegral_klDiv_eq_measureMutualInfo_add, ENNReal.add_sub_cancel_right h]

/-- Corollary 4.2. The output mixture attains the minimum over all
reference laws, giving an upper bound for each choice of reference. -/
theorem isLeast_lintegral_klDiv :
    IsLeast {d | ∃ R : Measure Y, IsProbabilityMeasure R ∧ d = ∫⁻ x, klDiv (κ x) R ∂μ}
      (measureMutualInfo (μ ⊗ₘ κ)) := by
  constructor
  · exact ⟨κ ∘ₘ μ, inferInstance, measureMutualInfo_compProd_eq_lintegral μ κ⟩
  rintro _ ⟨R, hR, rfl⟩
  rw [lintegral_klDiv_eq_measureMutualInfo_add]
  exact le_self_add

/-- The output law is the unique optimal reference when information is finite. -/
theorem lintegral_klDiv_eq_measureMutualInfo_iff :
    (∫⁻ x, klDiv (κ x) ν ∂μ) = measureMutualInfo (μ ⊗ₘ κ) ↔
      measureMutualInfo (μ ⊗ₘ κ) = ⊤ ∨ κ ∘ₘ μ = ν := by
  rw [lintegral_klDiv_eq_measureMutualInfo_add, add_eq_self_iff, klDiv_eq_zero_iff]

-- Example 3.1 refutes unconditional uniqueness in Theorem 4.3.
-- Every product law minimizes for the noiseless standard Gaussian, even a point mass.
private example (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    let R := (gaussianReal 0 1).map fun x => (x, x)
    measureMutualInfo R = ⊤ ∧ klDiv R (ν₁.prod ν₂) = measureMutualInfo R := by
  intro R
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := (measureMutualInfo_diagonal (gaussianReal 0 1)).2
  exact ⟨h, (klDiv_prod_eq_measureMutualInfo_iff R ν₁ ν₂).mpr (.inl h)⟩

end Cslib.Probability
