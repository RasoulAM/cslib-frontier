/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, `Mathlib/InformationTheory/KullbackLeibler/Product.lean`)

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Tensorization of the Kullback–Leibler divergence

The Kullback–Leibler divergence of product probability measures is the sum of the divergences of
the factors. This is the measure-theoretic form; the finite-distribution form for `PMF`s is
`Cslib.Probability.PMF.toReal_klDiv_pi` in `Probability/Divergence/Pi`.

The binary case follows from Mathlib's chain rule `InformationTheory.klDiv_compProd_eq_add`
applied to constant kernels, with a swap of the factors (`klDiv` is invariant under measurable
equivalences, by the data processing inequality in both directions). The finite case follows by
induction on `Fin n`, splitting off the first coordinate with `MeasurableEquiv.piFinSuccAbove`.

## Main results

* `Cslib.Probability.klDiv_map_measurableEmbedding`: `klDiv` is invariant under a measurable
  embedding.
* `Cslib.Probability.klDiv_prod`: `klDiv (μ.prod ν) (μ'.prod ν') = klDiv μ μ' + klDiv ν ν'`.
* `Cslib.Probability.klDiv_pi`: the divergence of finite products is the sum of the coordinate
  divergences.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 2.16(d)
  and Corollary 2.18, pp. 33–35.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- Divergence is preserved by a measurable embedding. Between standard Borel
spaces this includes every measurable injection by `Measurable.measurableEmbedding`. -/
theorem klDiv_map_measurableEmbedding {f : α → β} (hf : MeasurableEmbedding f)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  cases isEmpty_or_nonempty α with
  | inl h => simp [show μ = ν from Subsingleton.elim _ _]
  | inr h =>
    refine le_antisymm (klDiv_map_le μ ν hf.measurable) ?_
    have he := klDiv_map_le (μ.map f) (ν.map f) hf.measurable_invFun
    rwa [Measure.map_map hf.measurable_invFun hf.measurable,
      Measure.map_map hf.measurable_invFun hf.measurable, hf.leftInverse_invFun.id,
      Measure.map_id, Measure.map_id] at he

/-- **Tensorization** of the Kullback–Leibler divergence for binary products of probability
measures: `klDiv (μ.prod ν) (μ'.prod ν') = klDiv μ μ' + klDiv ν ν'`. -/
theorem klDiv_prod (μ μ' : Measure α) (ν ν' : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    klDiv (μ.prod ν) (μ'.prod ν') = klDiv μ μ' + klDiv ν ν' := by
  have hchain := klDiv_compProd_eq_add μ μ' (Kernel.const α ν) (Kernel.const α ν')
  simp only [Measure.compProd_const] at hchain
  rw [hchain]
  congr 1
  rw [← klDiv_map_measurableEmbedding MeasurableEquiv.prodComm.measurableEmbedding]
  change klDiv ((μ.prod ν).map Prod.swap) ((μ.prod ν').map Prod.swap) = _
  rw [Measure.prod_swap, Measure.prod_swap, ← Measure.compProd_const, ← Measure.compProd_const,
    klDiv_compProd_left]

/-- **Tensorization** of the Kullback–Leibler divergence over finitely many independent
coordinates: the divergence of the product measures is the sum of the coordinate divergences. -/
theorem klDiv_pi : ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)],
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i)
  | 0, _, _, μ, ν, _, _ => by
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν, klDiv_self]
    simp
  | n + 1, α, _, μ, ν, _, _ => by
    rw [← klDiv_map_measurableEmbedding (MeasurableEquiv.piFinSuccAbove α 0).measurableEmbedding,
      (measurePreserving_piFinSuccAbove μ 0).map_eq,
      (measurePreserving_piFinSuccAbove ν 0).map_eq, klDiv_prod, klDiv_pi, Fin.sum_univ_succ]
    rfl

end Cslib.Probability
