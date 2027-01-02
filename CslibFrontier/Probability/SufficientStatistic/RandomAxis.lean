/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SufficientStatistic
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Probability.Independence.Conditional
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.SufficientStatistic.Information
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# Information equality without sufficiency

The observation contains a point on a horizontal or vertical line, together
with the orientation. Discarding the orientation preserves mutual information
for every prior. For finite information the fixed coordinate must be an atom
of the corresponding marginal, so the orientation is recoverable. But a single
reverse channel for all lines would have to report both orientations almost
surely under the same planar Gaussian law.

This is a counterexample to (d) implying (a) in [PolyanskiyWu2025],
CUP prepublication 2024-08-16, Theorem 3.9, p. 54.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

private noncomputable def point (p : Bool × ℝ) (z : ℝ) : ℝ × ℝ :=
  if p.1 then (p.2, z) else (z, p.2)

private lemma measurable_point (p : Bool × ℝ) : Measurable (point p) := by
  unfold point
  split <;> fun_prop

local notation "Θ" => Bool × ℝ
local notation "Y" => ℝ × ℝ
local notation "γ" => gaussianReal 0 1

private lemma axis_information (J : Kernel Θ (Y × Bool)) [IsMarkovKernel J]
    (hj : ∀ p, J p = (γ).map fun z => (point p z, p.1))
    (hy : ∀ p, J.fst p = (γ).map (point p)) (μ : Measure Θ) [IsProbabilityMeasure μ] :
    measureMutualInfo (μ ⊗ₘ J) = measureMutualInfo (μ ⊗ₘ J.fst) := by
  rw [measureMutualInfo_fst_eq_iff]
  by_cases h : measureMutualInfo (μ ⊗ₘ J.fst) = ⊤
  · exact Or.inl h
  right
  have ha := (klDiv_ne_top_iff.mp h).1
  rw [Measure.fst_compProd, ← Measure.compProd_const] at ha
  let ν := (μ ⊗ₘ J.fst).snd
  let s := {x : ℝ | 0 < ν.fst {x}}
  have hs : s.Countable := Measure.countable_meas_level_set_pos (μ := ν.fst) measurable_id
  classical
  let b := fun t : Y => if t.1 ∈ s then true else false
  have hb : Measurable b :=
    measurable_const.ite (measurable_fst hs.measurableSet) measurable_const
  refine ⟨Kernel.deterministic b hb, inferInstance, ?_⟩
  filter_upwards [Measure.absolutelyContinuous_compProd_right_iff.mp ha] with p hp
  rw [Kernel.const_apply, hy] at hp
  rw [Measure.compProd_deterministic, Measure.fst, ← Kernel.fst_apply, hy, hj,
    Measure.map_map
      (show Measurable (fun t => (t, b t)) from measurable_id.prodMk hb) (measurable_point _)]
  apply Measure.map_congr
  rcases p with ⟨_ | _, a⟩
  · have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    filter_upwards [show ∀ᵐ z ∂γ, z ∉ s by simpa [ae_iff] using hs.measure_zero γ] with z hz
    simp [point, b, hz]
  have hm : a ∈ s := by
    by_contra hn
    have he : ν.fst {a} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hn)
    have hh := hp (show ν (Prod.fst ⁻¹' {a}) = 0 by
      rwa [Measure.fst_apply (measurableSet_singleton _)] at he)
    rw [Measure.map_apply (measurable_point _) (measurable_fst (measurableSet_singleton _))] at hh
    simp [point, Set.preimage] at hh
  exact Filter.Eventually.of_forall fun z => by simp [point, b, hm]

/-- Preserving mutual information under every prior does not imply sufficiency,
even for a deterministic projection between standard Borel spaces. A prior
randomizing the orientation and location also refutes the Markov condition. -/
theorem exists_information_eq_not_sufficient :
    ∃ (J : Kernel Θ (Y × Bool)) (_ : IsMarkovKernel J),
      ¬ IsSufficientStatistic J (Kernel.deterministic Prod.fst measurable_fst) ∧
      (∃ (μ : Measure Θ) (_ : IsProbabilityMeasure μ),
        ¬ Prod.fst ⟂ᵢ[(Prod.fst ∘ Prod.snd : Θ × Y × Bool → Y),
          measurable_fst.comp measurable_snd; μ ⊗ₘ J] Prod.snd) ∧
      ∀ μ : Measure Θ, IsProbabilityMeasure μ →
        measureMutualInfo (μ ⊗ₘ J) = measureMutualInfo (μ ⊗ₘ J.fst) := by
  let F := fun p : Θ × ℝ => (point p.1 p.2, (Prod.fst p).1)
  have hf : Measurable F := by
    unfold F point
    apply Measurable.prodMk _ (by fun_prop)
    apply Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) <;> fun_prop
  let J := (Kernel.id ×ₖ Kernel.const Θ γ).map F
  have hJ : IsMarkovKernel J := Kernel.IsMarkovKernel.map _ hf
  have hj (p : Θ) : J p = (γ).map fun z => (point p z, p.1) := by
    unfold J
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply,
      Kernel.const_apply, Measure.dirac_prod, Measure.map_map hf (by fun_prop)]
    rfl
  have hy (p : Θ) : J.fst p = (γ).map (point p) := by
    rw [Kernel.fst_apply, hj, Measure.map_map measurable_fst
      ((measurable_point _).prodMk measurable_const)]
    rfl
  let π := (PMF.uniformOfFintype Bool).toMeasure
  let μ := π.prod γ
  suffices hn : ∀ R : Kernel Y (Y × Bool), IsMarkovKernel R →
      ¬ ∀ᵐ p ∂μ, R ∘ₘ J.fst p = J p by
    refine ⟨J, hJ, ?_, ⟨μ, inferInstance, ?_⟩, fun ν _ => axis_information J hj hy ν⟩
    · intro h
      obtain ⟨R, hR, hr⟩ := h.exists_comp_eq
      apply hn R hR
      apply Filter.Eventually.of_forall
      intro p
      simpa only [Measure.deterministic_comp_eq_map, Kernel.fst_apply, Measure.fst] using hr p
    intro h
    obtain ⟨R, hR, hr⟩ := (condIndepFun_iff_common_reverse μ J).mp
      (h.comp measurable_id measurable_snd)
    apply hn (Kernel.id ×ₖ R) inferInstance
    filter_upwards [hr] with p hp
    rw [Kernel.fst_apply, ← Measure.compProd_eq_comp_prod]
    exact hp.symm
  intro R hR hr
  let E : Set (Y × Bool) := Prod.snd ⁻¹' {true}
  have hE : MeasurableSet E := measurable_snd (measurableSet_singleton _)
  let q := fun t => R t E
  have hm : Measurable q := R.measurable_coe hE
  have he (b : Bool) : ∀ᵐ a ∂γ,
      ∫⁻ z, q (point (b, a) z) ∂γ = if b then 1 else 0 := by
    have hb : π {b} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact PMF.mem_support_uniformOfFintype _
    filter_upwards [ae_iff_of_countable.mp (Measure.ae_ae_of_ae_prod hr) b hb] with a ha
    have hh := congrArg (fun ρ : Measure (Y × Bool) => ρ E) ha
    change (R ∘ₘ J.fst (b, a)) E = J (b, a) E at hh
    rw [hy, Measure.bind_apply hE R.aemeasurable, lintegral_map hm (measurable_point _),
      hj, Measure.map_apply ((measurable_point _).prodMk measurable_const) hE] at hh
    cases b <;> simpa [q, E, Set.preimage] using hh
  have hs := lintegral_lintegral_swap (μ := γ) (ν := γ) (f := fun x y => q (x, y))
    hm.aemeasurable
  change (∫⁻ x, ∫⁻ y, q (point (true, x) y) ∂γ ∂γ) =
    ∫⁻ y, ∫⁻ x, q (point (false, y) x) ∂γ ∂γ at hs
  rw [lintegral_congr_ae (he true), lintegral_congr_ae (he false)] at hs
  simp at hs

end Cslib.Probability
