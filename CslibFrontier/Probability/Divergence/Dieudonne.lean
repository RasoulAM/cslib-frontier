/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order.WithTop
public import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.MeasureTheory.Constructions.Dieudonne

/-!
# Normality does not suffice for continuous tests of divergence

The Dieudonné measure below the first uncountable ordinal and the point
mass at the new top agree on continuous functions despite being singular.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter Set Order Ordinal Cardinal
open scoped ENNReal Topology BoundedContinuousFunction Dieudonne

private lemma measurable_inclusion {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [Fact (Order.cof α ≠ ℵ₀)] [TopologicalSpace α] [OrderTopology α]
    [MeasurableSpace (WithTop α)] [BorelSpace (WithTop α)] :
    Measurable (fun a : α => (a : WithTop α)) := by
  apply measurable_of_isClosed
  intro s hs
  have hc := hs.preimage WithTop.continuous_coe
  by_cases h : IsCofinal ((fun a : α => (a : WithTop α)) ⁻¹' s)
  · refine Dieudonne.measurableSet_of_isClub ⟨?_, h⟩
    intro d hd hn _ a ha
    exact hc.closure_subset (closure_mono hd (ha.mem_closure hn))
  exact Dieudonne.measurableSet_of_not_isStationary (fun ht => h ht.isCofinal)

private lemma continuous_ae_top {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [Fact (Order.cof α ≠ ℵ₀)] [TopologicalSpace α] [OrderTopology α] [NoMaxOrder α]
    {f : WithTop α → ℝ} (hf : Continuous f) :
    ∀ᵐ x : α ∂Dieudonne.measure, f x = f ⊤ := by
  have hl : Tendsto id (ae (Dieudonne.measure (α := α))) atTop := by
    apply tendsto_atTop.mpr
    intro a
    rw [ae_iff]
    apply Dieudonne.measure_of_not_isCofinal
    intro h
    obtain ⟨b, hb, hab⟩ := h a
    exact hb hab
  have ht := (hf.continuousAt (x := ⊤)).tendsto.comp (WithTop.tendsto_coe_atTop.comp hl)
  obtain ⟨u, -, hu, he⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hm (n : ℕ) : ∀ᵐ x : α ∂Dieudonne.measure, dist (f x) (f ⊤) ≤ u n :=
    (Metric.tendsto_nhds.mp ht (u n) (hu n)).mono fun _ h => h.le
  filter_upwards [ae_all_iff.mpr hm] with x hx
  exact dist_le_zero.mp (ge_of_tendsto he (Eventually.of_forall hx))

/-- Counterexample to (4.12) with just normality in [PolyanskiyWu2025],
CUP prepublication 2024-08-16, Theorem 4.6, p. 72. The order topology
is normal and the laws are Borel probability measures. Every continuous
test gives objective zero, whereas the divergence is infinite. The space
falls outside the standing standard Borel convention on p. 2, so this
does not disprove the assertion under that convention. -/
theorem exists_normal_infinite_klDiv_zero_continuous_tests :
    let X := WithTop (Iio ω₁)
    letI : MeasurableSpace X := borel X
    NormalSpace X ∧ ∃ P Q : Measure X, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      klDiv P Q = ⊤ ∧ ∀ f : X →ᵇ ℝ,
        (∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q) = 0 := by
  intro X
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hα : Nonempty (Iio ω₁) := ⟨⟨0, omega_pos 1⟩⟩
  have hm : NoMaxOrder (Iio ω₁) :=
    ⟨fun x => ⟨⟨succ x.val, (isSuccLimit_omega 1).succ_lt x.property⟩, lt_succ x.val⟩⟩
  let T := Dieudonne.measure (α := Iio ω₁)
  have ht : IsProbabilityMeasure T := ⟨Dieudonne.measure_of_isClub IsClub.univ⟩
  let g : Iio ω₁ → X := fun a => (a : WithTop (Iio ω₁))
  have hg : Measurable g := measurable_inclusion
  refine ⟨inferInstance, Measure.dirac ⊤, T.map g, inferInstance,
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩,
    klDiv_of_not_ac ?_, ?_⟩
  · intro h
    have hn : T.map g {⊤} = 0 := by
      rw [Measure.map_apply hg (measurableSet_singleton _)]
      have he : g ⁻¹' {⊤} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ => WithTop.coe_ne_top
      rw [he, measure_empty]
    simpa using h hn
  intro f
  have he : (fun a => Real.exp (f (g a))) =ᵐ[T] fun _ => Real.exp (f ⊤) :=
    (continuous_ae_top f.continuous).mono fun _ h => congrArg Real.exp h
  rw [integral_dirac, integral_map hg.aemeasurable f.continuous.rexp.aestronglyMeasurable,
    integral_congr_ae he, integral_const, probReal_univ, one_smul, Real.log_exp, _root_.sub_self]

end Cslib.Probability
