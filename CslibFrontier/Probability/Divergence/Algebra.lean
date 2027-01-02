/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Divergence.Quantization
import CslibFrontier.Probability.Divergence
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Relative entropy on an algebra of sets

Use the fibers of a finite quantizer as partition cells. The construction
only evaluates set functions on these cells, so values off the algebra
are immaterial. For measures it agrees with ordinary relative entropy
when all measurable sets are available.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

variable {X : Type*} {A B : Set (Set X)}

/-- Divergence over an algebra, [PolyanskiyWu2025], CUP prepublication
2024-08-16, Definition 4.10, p. 79. The inputs can be any finite nonnegative
set functions, in particular finitely additive contents. A positive mass on
a reference-null cell gives infinity. A zero numerator contributes zero.
We use extended reals because the total masses need not agree. -/
noncomputable def algebraKL (P Q : Set X → ℝ≥0) (A : Set (Set X)) : EReal :=
  open Classical in
  ⨆ (n : ℕ) (f : X → Fin n) (_ : ∀ i, f ⁻¹' {i} ∈ A),
    if ∀ i, P (f ⁻¹' {i}) ≠ 0 → Q (f ⁻¹' {i}) ≠ 0 then
      (↑(∑ i, (P (f ⁻¹' {i}) : ℝ) * Real.log ((P (f ⁻¹' {i}) : ℝ) / Q (f ⁻¹' {i}))) : EReal)
    else ⊤

/-- Monotonicity, [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 4.11, p. 79, (4.22). -/
theorem algebraKL_mono (P Q : Set X → ℝ≥0) (h : A ⊆ B) :
    algebraKL P Q A ≤ algebraKL P Q B := by
  unfold algebraKL
  exact iSup_le fun n => iSup_le fun f => iSup_le fun hf =>
    le_iSup_of_le n (le_iSup_of_le f (le_iSup_of_le (fun i => h (hf i)) le_rfl))

/-- Increasing union clause of [PolyanskiyWu2025], CUP prepublication
2024-08-16, Theorem 4.11, p. 80. Each finite partition belongs to a
single stage. -/
theorem tendsto_algebraKL_iUnion {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    (P Q : Set X → ℝ≥0) {F : ι → Set (Set X)}
    (h : Monotone F) :
    Tendsto (fun k => algebraKL P Q (F k)) atTop (𝓝 (algebraKL P Q (⋃ k, F k))) := by
  have he : algebraKL P Q (⋃ k, F k) = ⨆ k, algebraKL P Q (F k) := by
    refine le_antisymm ?_ (iSup_le fun k => algebraKL_mono P Q (subset_iUnion F k))
    unfold algebraKL
    refine iSup_le fun n => iSup_le fun f => iSup_le fun hf => ?_
    have ht : ∀ᶠ k in atTop, ∀ i, f ⁻¹' {i} ∈ F k := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hf i)
      exact (eventually_ge_atTop j).mono fun k hk => h hk hj
    obtain ⟨k, hk⟩ := ht.exists
    exact le_iSup_of_le k (le_iSup_of_le n (le_iSup_of_le f (le_iSup_of_le hk le_rfl)))
  rw [he]
  exact tendsto_atTop_iSup fun _ _ hij => algebraKL_mono P Q (h hij)

variable [MeasurableSpace X]

private lemma finite_klDiv_eq {n : ℕ} (P Q : Measure (Fin n))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (↑(klDiv P Q) : EReal) =
    if ∀ i, (P {i}).toNNReal ≠ 0 → (Q {i}).toNNReal ≠ 0 then
      (↑(∑ i, P.real {i} * Real.log (P.real {i} / Q.real {i})) : EReal)
    else ⊤ := by
  have he : (∀ i, (P {i}).toNNReal ≠ 0 → (Q {i}).toNNReal ≠ 0) ↔
      P.toPMF.support ⊆ Q.toPMF.support := by
    simp [ENNReal.toNNReal_ne_zero, measure_ne_top, Set.subset_def, PMF.mem_support_iff,
      Measure.toPMF_apply]
  by_cases h : P.toPMF.support ⊆ Q.toPMF.support
  · rw [ite_eq_left (he.mpr h), ← EReal.coe_ennreal_toReal
      (show klDiv P Q ≠ ⊤ by simpa using PMF.klDiv_toMeasure_ne_top_iff.mpr h)]
    exact congrArg (fun r : ℝ => (r : EReal)) (by
      simpa only [Measure.toPMF_toMeasure, Measure.toPMF_apply, Measure.real] using
        PMF.toReal_klDiv_toMeasure h)
  have ht := not_ne_iff.mp (mt PMF.klDiv_toMeasure_ne_top_iff.mp h)
  rw [Measure.toPMF_toMeasure, Measure.toPMF_toMeasure] at ht
  rw [ite_eq_right (mt he.mp h), ht, EReal.coe_ennreal_top]

/-- On measurable cells the partition sum is the divergence of the induced
finite laws. No countable generation of the ambient space is needed. -/
theorem algebraKL_eq_iSup_map (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hA : ∀ s ∈ A, MeasurableSet s) :
    algebraKL (fun s => (P s).toNNReal) (fun s => (Q s).toNNReal) A =
      ⨆ (n : ℕ) (f : X → Fin n) (_ : ∀ i, f ⁻¹' {i} ∈ A),
        (↑(klDiv (P.map f) (Q.map f)) : EReal) := by
  classical
  unfold algebraKL
  refine iSup_congr fun n => iSup_congr fun f => iSup_congr fun hf => ?_
  have hm : Measurable f := measurable_to_countable fun x => hA _ (hf (f x))
  rw [finite_klDiv_eq]
  simp only [Measure.real, Measure.map_apply hm (measurableSet_singleton _)]
  rfl

/-- Agreement with ordinary KL divergence for probability laws on a
σ-algebra, by finite quantization. -/
theorem algebraKL_measurableSet (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    algebraKL (fun s => (P s).toNNReal) (fun s => (Q s).toNNReal) {s | MeasurableSet s} =
      ↑(klDiv P Q) := by
  rw [algebraKL_eq_iSup_map P Q (fun _ h => h)]
  refine le_antisymm (iSup_le fun n => iSup_le fun f => iSup_le fun hf =>
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (klDiv_map_le P Q (measurable_to_countable fun x => hf (f x)))) ?_
  suffices ∀ b : EReal, (∀ (n : ℕ) (f : X → Fin n) (_ : Measurable f),
      (↑(klDiv (P.map f) (Q.map f)) : EReal) ≤ b) → (↑(klDiv P Q) : EReal) ≤ b by
    exact this _ fun n f hf => le_iSup_of_le n (le_iSup_of_le f
      (le_iSup_of_le (fun i => hf (measurableSet_singleton i)) le_rfl))
  intro b hb
  have h₀ : 0 ≤ b :=
    (EReal.coe_ennreal_nonneg _).trans (hb 1 (fun _ => 0) measurable_const)
  rw [← EReal.coe_toENNReal h₀, EReal.coe_ennreal_le_coe_ennreal_iff, klDiv_eq_iSup_map_fin]
  refine iSup_le fun n => iSup_le fun f => iSup_le fun hf => ?_
  simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal (hb n f hf)

end Cslib.Probability
