/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, `Mathlib/InformationTheory/KullbackLeibler/ChainRule.lean`)

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import CslibFrontier.Probability.Divergence.Product
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# The Kullback–Leibler divergence of mixtures with a common mixing law

Let `π` be a finite measure on an index space `α` and `κ`, `η` finite kernels from `α` to `β`,
where `α` is countable or `β` is countably generated
(`MeasurableSpace.CountableOrCountablyGenerated α β`, which covers `β = ℝ` and `β = Fin d → ℝ`
for any `α`). The divergence between the joint laws `π ⊗ₘ κ` and `π ⊗ₘ η` is the average of the
conditional divergences, `∫⁻ a, klDiv (κ a) (η a) ∂π`
(`Cslib.Probability.klDiv_compProd_right_eq_lintegral`). This is the integral form of the
conditional divergence that Mathlib's chain rule `InformationTheory.klDiv_compProd_eq_add`
leaves as a TODO.

Forgetting the index is a measurable map, so by the data processing inequality
`InformationTheory.klDiv_map_le` the mixtures `κ ∘ₘ π` and `η ∘ₘ π` are at most as far apart:
`klDiv (κ ∘ₘ π) (η ∘ₘ π) ≤ ∫⁻ a, klDiv (κ a) (η a) ∂π`
(`Cslib.Probability.klDiv_comp_le_lintegral`). This is the convexity of the divergence in the
pair of its arguments, for mixtures with the same weights.

## Main results

* `Cslib.Probability.klDiv_compProd_right_eq_lintegral`: the divergence of joint laws with the
  same first marginal is the average conditional divergence.
* `Cslib.Probability.klDiv_comp_le_lintegral`: joint convexity for mixtures with a common
  mixing law.
* `Cslib.Probability.measurable_klDiv_kernel` and
  `Cslib.Probability.klDiv_compProd_eq_add_lintegral`: measurable conditional
  divergence and the chain rule for arbitrary versions of conditional laws.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Lemma 2.13,
  Definition 2.14, Theorems 2.15, 2.16(a,e) and 2.17, pp. 31–35.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  [MeasurableSpace.CountableOrCountablyGenerated α β]

private theorem klDiv_kernel_of_ac {κ η : Kernel α β} [IsFiniteKernel κ] [IsFiniteKernel η]
    {a : α} (h : κ a ≪ η a) :
    klDiv (κ a) (η a) = ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂(η a) := by
  rw [klDiv_eq_lintegral_klFun_of_ac h]
  refine lintegral_congr_ae ?_
  filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
  rw [hb]

/-- The divergence of two finite kernels is a measurable function of their input.
The absolute continuity set is measurable by
`ProbabilityTheory.Kernel.measurableSet_absolutelyContinuous` (Lemma 2.13). -/
@[fun_prop]
theorem measurable_klDiv_kernel (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable fun a => klDiv (κ a) (η a) := by
  classical
  let f := fun a b => ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal)
  have hm : Measurable (Function.uncurry f) := by unfold f Function.uncurry; fun_prop
  have hi : Measurable (fun a => ∫⁻ b, f a b ∂η a) := hm.lintegral_kernel_prod_right
  suffices he : (fun a => klDiv (κ a) (η a)) =
      {a | κ a ≪ η a}.piecewise (fun a => ∫⁻ b, f a b ∂η a) (fun _ => ⊤) by
    rw [he]
    exact hi.piecewise (Kernel.measurableSet_absolutelyContinuous κ η) measurable_const
  funext a
  by_cases h : κ a ≪ η a
  · rw [Set.piecewise_eq_of_mem _ _ _ (show a ∈ {a | κ a ≪ η a} from h)]
    exact klDiv_kernel_of_ac h
  · rw [Set.piecewise_eq_of_notMem _ _ _ (show a ∉ {a | κ a ≪ η a} from h)]
    exact klDiv_of_not_ac h

/-- **Conditional Kullback–Leibler divergence**: for finite kernels `κ`, `η`, the divergence
between `π ⊗ₘ κ` and `π ⊗ₘ η` is `∫⁻ a, klDiv (κ a) (η a) ∂π`. -/
theorem klDiv_compProd_right_eq_lintegral (π : Measure α) [IsFiniteMeasure π]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    klDiv (π ⊗ₘ κ) (π ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂π := by
  by_cases h_ac : ∀ᵐ a ∂π, κ a ≪ η a
  · have hac : π ⊗ₘ κ ≪ π ⊗ₘ η := Measure.absolutelyContinuous_compProd_right_iff.mpr h_ac
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    calc ∫⁻ p, ENNReal.ofReal (klFun ((π ⊗ₘ κ).rnDeriv (π ⊗ₘ η) p).toReal) ∂(π ⊗ₘ η)
        = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(π ⊗ₘ η) := by
          refine lintegral_congr_ae ?_
          filter_upwards [rnDeriv_measure_compProd_right π κ η] with p hp
          rw [hp]
      _ = ∫⁻ a, ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂(η a) ∂π :=
          Measure.lintegral_compProd (by fun_prop)
      _ = ∫⁻ a, klDiv (κ a) (η a) ∂π := by
          refine lintegral_congr_ae ?_
          filter_upwards [h_ac] with a ha
          exact (klDiv_kernel_of_ac ha).symm
  · rw [klDiv_of_not_ac (by rwa [Measure.absolutelyContinuous_compProd_right_iff]), eq_comm,
      ← top_le_iff]
    rw [ae_iff] at h_ac
    have hmeas : MeasurableSet {a | ¬κ a ≪ η a} :=
      (Kernel.measurableSet_absolutelyContinuous κ η).compl
    calc (⊤ : ℝ≥0∞) = ∫⁻ a, {a | ¬κ a ≪ η a}.indicator (fun _ => ⊤) a ∂π := by
          rw [lintegral_indicator_const hmeas, ENNReal.top_mul h_ac]
      _ ≤ ∫⁻ a, klDiv (κ a) (η a) ∂π := by
          refine lintegral_mono fun a => ?_
          by_cases ha : ¬κ a ≪ η a
          · rw [Set.indicator_of_mem (s := {a | ¬κ a ≪ η a}) ha, klDiv_of_not_ac ha]
          · rw [Set.indicator_of_notMem (s := {a | ¬κ a ≪ η a}) ha]
            exact bot_le

/-- Chain rule (2.24) with conditional divergence written as the expectation
in Definition 2.14. Any Markov kernels realizing the two joint laws work. -/
theorem klDiv_compProd_eq_add_lintegral (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_right_eq_lintegral]

/-- **Joint convexity of the Kullback–Leibler divergence** for mixtures of finite kernels with a
common mixing law: `klDiv (κ ∘ₘ π) (η ∘ₘ π) ≤ ∫⁻ a, klDiv (κ a) (η a) ∂π`. -/
theorem klDiv_comp_le_lintegral (π : Measure α) [IsFiniteMeasure π] (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    klDiv (κ ∘ₘ π) (η ∘ₘ π) ≤ ∫⁻ a, klDiv (κ a) (η a) ∂π := by
  rw [← Measure.snd_compProd, ← Measure.snd_compProd, ← klDiv_compProd_right_eq_lintegral]
  exact klDiv_map_le _ _ measurable_snd

omit [MeasurableSpace.CountableOrCountablyGenerated α β] in
private theorem klDiv_comp_eq_joint_iff [MeasurableSpace.CountableOrCountablyGenerated β α]
    {π ρ : Measure α} [IsFiniteMeasure π] [IsFiniteMeasure ρ]
    {κ η : Kernel α β} [IsFiniteKernel κ] [IsFiniteKernel η]
    {K L : Kernel β α} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : (π ⊗ₘ κ).map Prod.swap = (κ ∘ₘ π) ⊗ₘ K)
    (hL : (ρ ⊗ₘ η).map Prod.swap = (η ∘ₘ ρ) ⊗ₘ L) :
    klDiv (κ ∘ₘ π) (η ∘ₘ ρ) = klDiv (π ⊗ₘ κ) (ρ ⊗ₘ η) ↔
      klDiv (κ ∘ₘ π) (η ∘ₘ ρ) = ⊤ ∨ (∫⁻ b, klDiv (K b) (L b) ∂(κ ∘ₘ π)) = 0 := by
  have he := klDiv_map_measurableEmbedding MeasurableEquiv.prodComm.measurableEmbedding
    (π ⊗ₘ κ) (ρ ⊗ₘ η)
  change klDiv ((π ⊗ₘ κ).map Prod.swap) ((ρ ⊗ₘ η).map Prod.swap) = _ at he
  rw [hK, hL, klDiv_compProd_eq_add_lintegral] at he
  rw [← he]
  by_cases h : klDiv (κ ∘ₘ π) (η ∘ₘ ρ) = ⊤
  · simp [h]
  · rw [or_iff_right h, eq_comm]
    simpa only [add_zero] using (ENNReal.add_right_inj h
      (b := ∫⁻ b, klDiv (K b) (L b) ∂(κ ∘ₘ π)) (c := 0))

/-- Equality in joint convexity for any versions of the two reverse kernels.
Theorem 2.16(e) needs an extra case when the output divergence is infinite. -/
theorem klDiv_comp_eq_lintegral_iff [MeasurableSpace.CountableOrCountablyGenerated β α]
    (π : Measure α) [IsFiniteMeasure π] (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] (K L : Kernel β α) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : (π ⊗ₘ κ).map Prod.swap = (κ ∘ₘ π) ⊗ₘ K)
    (hL : (π ⊗ₘ η).map Prod.swap = (η ∘ₘ π) ⊗ₘ L) :
    klDiv (κ ∘ₘ π) (η ∘ₘ π) = (∫⁻ a, klDiv (κ a) (η a) ∂π) ↔
      klDiv (κ ∘ₘ π) (η ∘ₘ π) = ⊤ ∨ (∫⁻ b, klDiv (K b) (L b) ∂(κ ∘ₘ π)) = 0 := by
  rw [← klDiv_compProd_right_eq_lintegral]
  exact klDiv_comp_eq_joint_iff hK hL

omit [MeasurableSpace.CountableOrCountablyGenerated α β] in
/-- Equality in data processing (`InformationTheory.klDiv_comp_right_le`) for
any versions of the reverse kernels. The printed criterion in Theorem 2.17
requires the extra alternative of infinite output divergence. -/
theorem klDiv_comp_right_eq_iff [MeasurableSpace.CountableOrCountablyGenerated β α]
    (π ρ : Measure α) [IsFiniteMeasure π] [IsFiniteMeasure ρ]
    (κ : Kernel α β) [IsMarkovKernel κ] (K L : Kernel β α) [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : (π ⊗ₘ κ).map Prod.swap = (κ ∘ₘ π) ⊗ₘ K)
    (hL : (ρ ⊗ₘ κ).map Prod.swap = (κ ∘ₘ ρ) ⊗ₘ L) :
    klDiv (κ ∘ₘ π) (κ ∘ₘ ρ) = klDiv π ρ ↔
      klDiv (κ ∘ₘ π) (κ ∘ₘ ρ) = ⊤ ∨ (∫⁻ b, klDiv (K b) (L b) ∂(κ ∘ₘ π)) = 0 := by
  simpa only [klDiv_compProd_left] using klDiv_comp_eq_joint_iff hK hL

-- Both comparisons have output laws concentrated on opposite bits.
-- A reverse version can be changed at the other law's output point.
private example :
    let π := Measure.dirac true
    let ρ := Measure.dirac false
    let K := Kernel.id (α := Bool)
    let L := Kernel.const Bool ρ
    let J := Kernel.deterministic (!·) (by fun_prop : Measurable (fun b : Bool => !b))
    klDiv (K ∘ₘ π) (L ∘ₘ π) = ⊤ ∧
    klDiv (K ∘ₘ π) (L ∘ₘ π) = (∫⁻ x, klDiv (K x) (L x) ∂π) ∧
    (∫⁻ y, klDiv (K y) (J y) ∂(K ∘ₘ π)) ≠ 0 ∧
    klDiv (K ∘ₘ π) (K ∘ₘ ρ) = ⊤ ∧
    klDiv (K ∘ₘ π) (K ∘ₘ ρ) = klDiv π ρ ∧
    (∫⁻ y, klDiv (K y) (L y) ∂(K ∘ₘ π)) ≠ 0 := by
  intro π ρ K L J
  have hn : ¬ π ≪ ρ := fun h => by
    have := h (show ρ {true} = 0 by simp [ρ])
    simp [π] at this
  have hK : (π ⊗ₘ K).map Prod.swap = (K ∘ₘ π) ⊗ₘ K := by
    simp [π, K, Measure.dirac_compProd, Kernel.id_apply, Measure.map_dirac]
  have hL : (ρ ⊗ₘ K).map Prod.swap = (K ∘ₘ ρ) ⊗ₘ L := by
    simp [ρ, K, L, Measure.dirac_compProd, Kernel.id_apply, Measure.map_dirac,
      Measure.dirac_prod_dirac]
  have hJ : (π ⊗ₘ L).map Prod.swap = (L ∘ₘ π) ⊗ₘ J := by
    simp [π, ρ, J, L, Measure.dirac_compProd, Measure.const_comp,
      Kernel.deterministic_apply, Measure.map_dirac, Measure.dirac_prod_dirac]
  have h₁ : klDiv (K ∘ₘ π) (L ∘ₘ π) = ⊤ := by
    simpa [K, L, π, Measure.const_comp] using klDiv_of_not_ac hn
  have h₂ : klDiv (K ∘ₘ π) (K ∘ₘ ρ) = ⊤ := by
    simpa [K] using klDiv_of_not_ac hn
  have hne : klDiv π ρ ≠ 0 := (klDiv_of_not_ac hn).trans_ne ENNReal.top_ne_zero
  refine ⟨h₁, (klDiv_comp_eq_lintegral_iff π K L K J hK hJ).mpr (.inl h₁), ?_,
    h₂, (klDiv_comp_right_eq_iff π ρ K K L hK hL).mpr (.inl h₂), ?_⟩
  · simpa [K, J, π, ρ, Kernel.id_apply, Kernel.deterministic_apply] using hne
  simpa [K, L, π, Kernel.id_apply] using hne

end Cslib.Probability
