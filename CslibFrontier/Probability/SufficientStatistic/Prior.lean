/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SufficientStatistic
public import Mathlib.Probability.Independence.Conditional
import CslibFrontier.Probability.BitString.ProbabilityLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Prior-dependent reversals

A counterexample to the converse asserted in [PolyanskiyWu2025], Theorem 3.9.
A tape together with the probability limit of its bits is observed. Projecting to
the tape forgets nothing under any fixed prior, since some subsequence recovers
the limit almost surely. A reverse valid for all parameters would give a Borel
indicator for the limit in probability.

## Main results

* `Cslib.Probability.exists_condIndepFun_not_sufficient`
-/

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Filter Topology BitString
open scoped ENNReal

local notation "Tape" => (ℕ → Bool)

private lemma decoder {Θ : Type} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    {F : Θ → Tape → Tape} {b : Θ → Bool} (hf : Measurable (Function.uncurry F))
    (hb : Measurable b)
    (hl : ∀ θ, Tendsto (fun i => coinFlips {t | F θ t i ≠ b θ}) atTop (𝓝 0)) :
    ∃ g : Tape → Bool, Measurable g ∧ ∀ᵐ θ ∂μ, ∀ᵐ t ∂coinFlips, g (F θ t) = b θ := by
  classical
  let E := fun i => {p : Θ × Tape | F p.1 p.2 i ≠ b p.1}
  have hm (i) : MeasurableSet (E i) :=
    (measurableSet_eq_fun ((measurable_pi_apply i).comp hf) (hb.comp measurable_fst)).compl
  let ν := μ.prod coinFlips
  have ht : Tendsto (fun i => ν (E i)) atTop (𝓝 0) := by
    simp only [ν, Measure.prod_apply (hm _)]
    simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence
      (μ := μ) (f := fun _ => 0) (fun _ => 1) (fun i =>
        measurable_measure_prodMk_left (ν := coinFlips) (hm i))
      (fun _ => Eventually.of_forall fun _ => prob_le_one) (by simp)
      (Eventually.of_forall hl)
  obtain ⟨ε, hp, hs⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  choose k hk using fun i => (ht.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr (hp i)))).exists
  have hsum : ∑' i, ν (E (k i)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_of_lt (hs.trans_le le_top)) (tsum_le_tsum fun i => (hk i).le)
  let A := {x : Tape | ∀ᶠ i in atTop, x (k i) = true}
  have hA : MeasurableSet A := by
    simp only [A, eventually_atTop, Set.ofPred_exists, Set.ofPred_forall]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  refine ⟨fun x => if x ∈ A then true else false,
    measurable_const.ite hA measurable_const, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_eventually_notMem hsum)] with θ hθ
  filter_upwards [hθ] with t ht'
  have he : ∀ᶠ i in atTop, F θ t (k i) = b θ := by
    filter_upwards [ht'] with i hi using not_not.mp hi
  have ha : F θ t ∈ A ↔ b θ = true := by
    constructor
    · intro h
      obtain ⟨i, hi, hi'⟩ := (he.and h).exists
      exact hi.symm.trans hi'
    intro h
    exact he.mono fun i hi => hi.trans h
  simp [ha]

open TopologicalSpace

private lemma simulation :
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (_ : StandardBorelSpace Θ)
      (F : Θ → Tape → Tape) (b : Θ → Bool),
      Measurable (Function.uncurry F) ∧ Measurable b ∧
      (∀ θ, Tendsto (fun i => coinFlips {t | F θ t i ≠ b θ}) atTop (𝓝 0)) ∧
      ∀ g : Tape → Bool, Measurable g → ∃ θ, ∀ t, g (F θ t) ≠ b θ := by
  have : PolishSpace C(Tape, Tape) := by
    have : (uniformity Bool).IsCountablyGenerated := by
      rw [DiscreteUniformity.eq_principal_setRelId]
      infer_instance
    have : (uniformity C(Tape, Tape)).IsCountablyGenerated := inferInstance
    have : IsCompletelyMetrizableSpace C(Tape, Tape) :=
      IsCompletelyMetrizableSpace.of_completeSpace_metrizable (X := C(Tape, Tape))
    infer_instance
  borelize C(Tape, Tape)
  let S := {p : C(Tape, Tape) × Bool |
    Tendsto (fun i => coinFlips {t | p.1 t i ≠ p.2}) atTop (𝓝 0)}
  have hm : MeasurableSet S := by
    refine measurableSet_tendsto _ fun i => ?_
    let E := {z : (C(Tape, Tape) × Bool) × Tape | z.1.1 z.2 i ≠ z.1.2}
    have he : Continuous (fun z : (C(Tape, Tape) × Bool) × Tape => z.1.1 z.2 i) :=
      (continuous_apply i).comp (continuous_fst.fst.eval continuous_snd)
    have hE : MeasurableSet E :=
      (measurableSet_eq_fun he.measurable measurable_fst.snd).compl
    exact measurable_measure_prodMk_left (ν := coinFlips) hE
  refine ⟨S, inferInstance, hm.standardBorel, fun p => p.val.1, fun p => p.val.2,
    ?_, measurable_subtypeVal.snd, fun p => p.property, ?_⟩
  · exact (continuous_fst.subtypeVal.fst.eval continuous_snd).measurable
  intro g hg
  obtain ⟨f, b, ht, he⟩ := exists_probabilityLimit_ne hg
  exact ⟨⟨(f, b), ht⟩, he⟩

private lemma no_reverse {Θ : Type} {F : Θ → Tape → Tape} {b : Θ → Bool}
    (hf : ∀ θ, Measurable (F θ))
    (hn : ∀ g : Tape → Bool, Measurable g → ∃ θ, ∀ t, g (F θ t) ≠ b θ)
    (R : Kernel Tape (Tape × Bool))
    (hr : ∀ θ, R ∘ₘ coinFlips.map (F θ) =
      coinFlips.map fun t => (F θ t, b θ)) : False := by
  classical
  let E : Set (Tape × Bool) := Prod.snd ⁻¹' {true}
  have hE : MeasurableSet E := measurable_snd (measurableSet_singleton _)
  let g := fun x => if R x E = 0 then false else true
  have hg : Measurable g :=
    measurable_const.ite (measurableSet_eq_fun (R.measurable_coe hE) measurable_const)
      measurable_const
  obtain ⟨θ, hθ⟩ := hn g hg
  have hh := congrArg (fun P : Measure (Tape × Bool) => P E) (hr θ)
  rw [Measure.bind_apply hE R.aemeasurable, lintegral_map (R.measurable_coe hE) (hf θ),
    Measure.map_apply ((hf θ).prodMk measurable_const) hE] at hh
  cases he : b θ with
  | false =>
    have hz : (∫⁻ t, R (F θ t) E ∂coinFlips) = 0 := by
      simpa [E, Set.preimage, he] using hh
    obtain ⟨t, ht⟩ := ((lintegral_eq_zero_iff ((R.measurable_coe hE).comp (hf θ))).mp hz).exists
    exact hθ t ((ite_eq_left (show R (F θ t) E = 0 from ht)).trans he.symm)
  | true =>
    have hz (t) : R (F θ t) E = 0 := by
      by_contra h
      exact hθ t ((ite_eq_right h).trans he.symm)
    simp only [hz, lintegral_zero] at hh
    simp [he, E, Set.preimage] at hh

/-- Counterexample to (b) implying (a) in [PolyanskiyWu2025], CUP prepublication
2024-08-16, Theorem 3.9, p. 54. A single Borel experiment and deterministic
projection satisfy the reverse Markov condition for every prior. No common
reverse kernel works at every parameter value. -/
public theorem exists_condIndepFun_not_sufficient :
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (_ : StandardBorelSpace Θ)
      (P : Kernel Θ (Tape × Bool)) (_ : IsMarkovKernel P),
      ¬ IsSufficientStatistic P (Kernel.deterministic Prod.fst measurable_fst) ∧
      ∀ μ : Measure Θ, ∀ [IsProbabilityMeasure μ],
        Prod.fst ⟂ᵢ[(Prod.fst ∘ Prod.snd : Θ × Tape × Bool → Tape),
          measurable_fst.comp measurable_snd; μ ⊗ₘ P] Prod.snd := by
  obtain ⟨Θ, m, hΘ, F, b, hf, hb, ht, hn⟩ := simulation
  let L := fun p : Θ × Tape => (F p.1 p.2, b p.1)
  have hl : Measurable L := hf.prodMk (hb.comp measurable_fst)
  let P := (Kernel.id ×ₖ Kernel.const Θ coinFlips).map L
  have hP : IsMarkovKernel P := Kernel.IsMarkovKernel.map _ hl
  have hp (θ : Θ) : P θ = coinFlips.map fun t => (F θ t, b θ) := by
    unfold P
    rw [Kernel.map_apply _ hl, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hl (by fun_prop)]
    rfl
  have hm (θ : Θ) : Measurable (F θ) := hf.comp (measurable_const.prodMk measurable_id)
  refine ⟨Θ, m, hΘ, P, hP, ?_, fun μ _ => ?_⟩
  · intro h
    obtain ⟨R, hR, hr⟩ := h.exists_comp_eq
    refine no_reverse hm hn R fun θ => ?_
    have he := hr θ
    rw [hp, Measure.deterministic_comp_eq_map, Measure.map_map measurable_fst
      ((hm θ).prodMk measurable_const)] at he
    exact he
  obtain ⟨g, hg, ha⟩ := decoder μ hf hb ht
  have : Nonempty Θ := nonempty_of_isProbabilityMeasure μ
  let u : Θ × Tape × Bool → Tape := Prod.fst ∘ Prod.snd
  have hu : Measurable u := measurable_fst.comp measurable_snd
  let v := fun x : Tape => (x, g x)
  have hv : Measurable v := measurable_id.prodMk hg
  have he : Prod.snd =ᵐ[μ ⊗ₘ P] v ∘ u := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun measurable_snd (hv.comp hu))
    filter_upwards [ha] with θ hθ
    rw [hp]
    refine (ae_map_iff ((hm θ).prodMk measurable_const).aemeasurable
      (measurableSet_eq_fun measurable_id ((hv.comp hu).comp
        (measurable_const.prodMk measurable_id)))).mpr ?_
    filter_upwards [hθ] with t h
    simp [v, u, h]
  have hh := (condIndepFun_self_right (μ := μ ⊗ₘ P) measurable_fst hu).comp measurable_id hv
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight measurable_snd measurable_fst hu,
    condDistrib_congr_left he, condDistrib_congr_left he]
  exact (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
    (hv.comp hu) measurable_fst hu).mp hh

end Cslib.Probability
