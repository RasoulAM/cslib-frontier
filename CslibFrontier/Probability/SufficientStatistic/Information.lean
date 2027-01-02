/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SufficientStatistic
public import CslibFrontier.Probability.MutualInformation.Conditional
public import Mathlib.Data.List.TFAE
import CslibFrontier.Foundations.Analysis.ENNRealAdd
import CslibFrontier.Probability.Entropy.Infinite
import CslibFrontier.Probability.MutualInformation.Entropy
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Information preserved by a sufficient statistic

Conditional independence under a prior characterizes existence of a single
reverse kernel for almost every parameter under that prior.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 54, Theorem 3.9.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Θ X T : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace T]
    [StandardBorelSpace Θ] [StandardBorelSpace X]
    [StandardBorelSpace T]

omit [StandardBorelSpace Θ] in
/-- A correction of the information test in [PolyanskiyWu2025, Theorem 3.9(d)] for
a fixed prior, without any domination assumption. Given a Markov chain from the
parameter through the sample to the statistic, the reverse conditional independence
holds exactly when the statistic preserves information about every binary question
on the parameter. The parameter itself may have infinite information. -/
theorem condIndepFun_iff_information_binary {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω → Θ} {x : Ω → X} {t : Ω → T} (hθ : Measurable θ) (hx : Measurable x)
    (ht : Measurable t) (h : t ⟂ᵢ[x, hx; μ] θ) :
    x ⟂ᵢ[t, ht; μ] θ ↔ ∀ u : Θ → Bool, Measurable u →
      measureMutualInfo (μ.map fun ω => (t ω, u (θ ω))) =
        measureMutualInfo (μ.map fun ω => (x ω, u (θ ω))) := by
  classical
  constructor
  · intro hi u hu
    exact (measureMutualInfo_dataProcessing ht hx (hu.comp hθ)
      (h.comp measurable_id hu)).2.mpr (.inr (hi.comp measurable_id hu))
  intro he
  apply (condIndepFun_iff_condIndepSet_preimage hx hθ).mpr
  intro s r hs hr
  let u : Θ → Bool := fun a => decide (a ∈ r)
  have hur : u ⁻¹' {true} = r := by ext; simp [u]
  have hu : Measurable u := measurable_to_bool (hur.symm ▸ hr)
  have hi := (measureMutualInfo_dataProcessing ht hx (hu.comp hθ)
    (h.comp measurable_id hu)).2.mp (he u hu)
  have hp : IsProbabilityMeasure (μ.map fun ω => (t ω, u (θ ω))) :=
    (Measure.isProbabilityMeasure_map_iff (ht.prodMk (hu.comp hθ)).aemeasurable).mpr inferInstance
  have hn := (measureMutualInfo_le_entropy (μ.map fun ω => (t ω, u (θ ω)))).1
  rw [PMF.extendedEntropy_eq_ofReal] at hn
  have hind := hi.resolve_left (ne_top_of_le_ne_top (by finiteness) hn)
  have hd := (condIndepFun_iff_condIndepSet_preimage hx (hu.comp hθ)).mp hind
    s {true} hs (measurableSet_singleton true)
  simpa only [Set.preimage_comp, hur] using hd

omit [StandardBorelSpace Θ] in
private lemma reverse_joint (μ : Measure Θ) [IsProbabilityMeasure μ]
    (J : Kernel Θ (T × X)) [IsMarkovKernel J] (R : Kernel T X) [IsMarkovKernel R] :
    (let P := μ ⊗ₘ J
     P.map (fun p => ((p.2.1, p.1), p.2.2)) =
       P.map (fun p => (p.2.1, p.1)) ⊗ₘ R.prodMkRight Θ) ↔
      ∀ᵐ θ ∂μ, J θ = (J θ).fst ⊗ₘ R := by
  let e : Θ × T × X ≃ᵐ (T × Θ) × X := MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl X))
  let U := fun p : Θ × T × X => (p.2.1, p.1)
  have hu : Measurable U := by unfold U; fun_prop
  have he : (μ ⊗ₘ (J.fst ⊗ₖ R.prodMkLeft Θ)).map e =
      (μ ⊗ₘ J).map U ⊗ₘ R.prodMkRight Θ := by
    refine Measure.ext_of_lintegral _ fun l hl => ?_
    rw [lintegral_map hl e.measurable, Measure.lintegral_compProd (by fun_prop),
      Measure.lintegral_compProd hl, lintegral_map (by fun_prop) hu,
      Measure.lintegral_compProd (by
        exact (hl.lintegral_kernel_prod_right' (κ := R.prodMkRight Θ)).comp hu)]
    refine lintegral_congr fun θ => ?_
    rw [Kernel.compProd_apply_eq_compProd_sectR, Measure.lintegral_compProd (by fun_prop),
      Kernel.fst_apply,
      lintegral_map (by apply Measurable.lintegral_kernel_prod_right; fun_prop) measurable_fst]
    rfl
  change (μ ⊗ₘ J).map e = (μ ⊗ₘ J).map U ⊗ₘ R.prodMkRight Θ ↔ _
  rw [← he, e.map_measurableEquiv_injective.eq_iff, Kernel.compProd_eq_iff]
  simp only [Filter.EventuallyEq, Kernel.compProd_apply_eq_compProd_sectR, Kernel.fst_apply]
  rfl

/-- The parameter and the second component are conditionally independent given
the first component exactly when a common reverse kernel works almost surely. -/
theorem condIndepFun_iff_common_reverse (μ : Measure Θ) [IsProbabilityMeasure μ]
    (J : Kernel Θ (T × X)) [IsMarkovKernel J] :
    let P := μ ⊗ₘ J
    Prod.fst ⟂ᵢ[(Prod.fst ∘ Prod.snd : Θ × T × X → T), measurable_fst.comp measurable_snd; P]
      (Prod.snd ∘ Prod.snd) ↔
      ∃ R : Kernel T X, IsMarkovKernel R ∧ ∀ᵐ θ ∂μ, J θ = (J θ).fst ⊗ₘ R := by
  intro P
  have := nonempty_of_isProbabilityMeasure μ
  have : Nonempty X := (nonempty_of_isProbabilityMeasure P).map fun z => z.2.2
  let u := fun p : Θ × T × X => p.2.1
  let v := fun p : Θ × T × X => p.2.2
  have hu : Measurable u := measurable_fst.comp measurable_snd
  have hv : Measurable v := measurable_snd.comp measurable_snd
  change Prod.fst ⟂ᵢ[u, hu; P] v ↔ _
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hv measurable_fst hu,
    condDistrib_ae_eq_iff_measure_eq_compProd (hu.prodMk measurable_fst).aemeasurable
      hv.aemeasurable]
  constructor
  · exact fun h => ⟨condDistrib v u P, inferInstance, (reverse_joint μ J _).mp h⟩
  rintro ⟨R, hR, hr⟩
  have he := (reverse_joint μ J R).mpr hr
  have hm : P.map (fun p => (u p, v p)) = P.map u ⊗ₘ R := by
    refine Measure.ext_of_lintegral _ fun l hl => ?_
    have h := congrArg (fun M => ∫⁻ z, l (z.1.1, z.2) ∂M) he
    rw [Measure.lintegral_compProd (by fun_prop), lintegral_map (by fun_prop) (by fun_prop),
      lintegral_map (by fun_prop) (by fun_prop)] at h
    rw [lintegral_map hl (by fun_prop), Measure.lintegral_compProd hl,
      lintegral_map (by fun_prop) hu]
    exact h
  have hr' := condDistrib_ae_eq_of_measure_eq_compProd hu.aemeasurable hv.aemeasurable hm
  refine he.trans (Measure.compProd_congr ?_)
  refine ae_of_ae_map (μ := P.map (fun p => (u p, p.1))) (f := Prod.fst)
    (p := fun t => R t = condDistrib v u P t) measurable_fst.aemeasurable ?_
  rw [Measure.map_map measurable_fst (hu.prodMk measurable_fst)]
  exact hr'.symm

/-- Discarding the second observation preserves information about the
parameter exactly when the retained information is infinite or one reverse
channel works for almost every parameter under the prior. -/
theorem measureMutualInfo_fst_eq_iff (μ : Measure Θ) [IsProbabilityMeasure μ]
    (J : Kernel Θ (T × X)) [IsMarkovKernel J] :
    measureMutualInfo (μ ⊗ₘ J) = measureMutualInfo (μ ⊗ₘ J.fst) ↔
      measureMutualInfo (μ ⊗ₘ J.fst) = ⊤ ∨
        ∃ R : Kernel T X, IsMarkovKernel R ∧ ∀ᵐ θ ∂μ, J θ = (J θ).fst ⊗ₘ R := by
  let P := μ ⊗ₘ J
  have := nonempty_of_isProbabilityMeasure μ
  have : Nonempty X := (nonempty_of_isProbabilityMeasure P).map fun z => z.2.2
  let u := fun p : Θ × T × X => p.2.1
  let v := fun p : Θ × T × X => p.2.2
  have hu : Measurable u := measurable_fst.comp measurable_snd
  have hv : Measurable v := measurable_snd.comp measurable_snd
  have h := measureMutualInfo_chain_map (P := P) hu hv measurable_fst
  have he : (μ ⊗ₘ J.fst).map Prod.swap = P.map fun p => (u p, p.1) := by
    rw [Kernel.fst_eq, Measure.compProd_map measurable_fst,
      Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst)]
    rfl
  change measureMutualInfo (P.map Prod.swap) = _ at h
  rw [measureMutualInfo_swap, ← he, measureMutualInfo_swap] at h
  have hz := measureCondMutualInfo_eq_zero_iff_condIndepFun (P := P) hu hv measurable_fst
  have heq := hz.trans
    (Iff.trans ⟨fun h => h.symm, fun h => h.symm⟩ (condIndepFun_iff_common_reverse μ J))
  rw [← heq, show measureMutualInfo (μ ⊗ₘ J) = _ from h]
  exact ForMathlib.ENNReal.add_eq_self_iff _ _

/-- A fixed prior can only detect the need for a common reverse kernel
almost everywhere. Infinite output information gives equality automatically. -/
theorem measureMutualInfo_statistic_eq_iff (μ : Measure Θ) [IsProbabilityMeasure μ]
    (P : Kernel Θ X) [IsMarkovKernel P] (K : Kernel X T) [IsMarkovKernel K] :
    measureMutualInfo (μ ⊗ₘ P) = measureMutualInfo (μ ⊗ₘ (K ∘ₖ P)) ↔
      measureMutualInfo (μ ⊗ₘ (K ∘ₖ P)) = ⊤ ∨
        ∃ R : Kernel T X, IsMarkovKernel R ∧
          ∀ᵐ θ ∂μ, (K ∘ₘ P θ) ⊗ₘ R = (P θ ⊗ₘ K).map Prod.swap := by
  let J := P ⊗ₖ K.prodMkLeft Θ
  have hj (θ) : J θ = P θ ⊗ₘ K := by
    unfold J
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    rfl
  have he : measureMutualInfo (μ ⊗ₘ J) = measureMutualInfo (μ ⊗ₘ P) := by
    have hf : J.fst = P := by
      ext θ : 1
      rw [Kernel.fst_apply, hj]
      exact Measure.fst_compProd _ _
    rw [← hf]
    apply (measureMutualInfo_fst_eq_iff μ J).mpr
    refine Or.inr ⟨K, inferInstance, Filter.Eventually.of_forall fun θ => ?_⟩
    rw [hj, Measure.fst_compProd]
  have : IsMarkovKernel (J.map Prod.swap) := Kernel.IsMarkovKernel.map _ measurable_swap
  have hm := measureMutualInfo_fst_eq_iff μ (J.map Prod.swap)
  have hf : (J.map Prod.swap).fst = K ∘ₖ P := by
    ext θ : 1
    change ((J.map Prod.swap) θ).fst = _
    rw [Kernel.map_apply _ measurable_swap, hj, Measure.fst_map_swap, Measure.snd_compProd]
    rfl
  have hswap : measureMutualInfo (μ ⊗ₘ J.map Prod.swap) = measureMutualInfo (μ ⊗ₘ P) := by
    rw [Measure.compProd_map measurable_swap]
    exact (measureMutualInfo_map (μ ⊗ₘ J) MeasurableEmbedding.id
      MeasurableEquiv.prodComm.measurableEmbedding).trans he
  simp only [hswap, hf, Kernel.map_apply _ measurable_swap, hj, Measure.fst_map_swap,
    Measure.snd_compProd] at hm
  simpa only [eq_comm] using hm

omit [StandardBorelSpace T] in
private lemma prior_on_countable [Nonempty Θ] (s : Set Θ) (hs : s.Countable)
    (L : Kernel Θ T) [IsMarkovKernel L] :
    ∃ μ : Measure Θ, IsProbabilityMeasure μ ∧ measureMutualInfo (μ ⊗ₘ L) ≠ ⊤ ∧
      ∀ θ ∈ s, μ {θ} ≠ 0 := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hs
  have hm : Measurable f := measurable_of_countable _
  let q := PMF.geometric (1 / 2) (by norm_num) (by norm_num)
  let J := q.toMeasure ⊗ₘ L.comap f hm
  refine ⟨q.toMeasure.map f, (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    inferInstance, ?_, ?_⟩
  · have he : (q.toMeasure.map f) ⊗ₘ L = J.map (Prod.map f id) := by
      refine Measure.ext_of_lintegral _ fun l hl => ?_
      rw [Measure.lintegral_compProd hl, lintegral_map (by fun_prop) hm,
        lintegral_map hl (hm.prodMap measurable_id), Measure.lintegral_compProd (by fun_prop)]
      rfl
    rw [he]
    have hb := (measureMutualInfo_le_entropy (J.map Prod.swap)).1
    unfold J at hb
    simp only [measureMutualInfo_swap, Measure.snd_map_swap,
      Measure.fst_compProd, PMF.toMeasure_toPMF] at hb
    refine ne_top_of_le_ne_top ?_ ((measureMutualInfo_map_le J hm measurable_id).trans hb)
    unfold q
    rw [PMF.extendedEntropy_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · intro θ hθ
    obtain ⟨n, rfl⟩ := hf hθ
    rw [Measure.map_apply hm (measurableSet_singleton _)]
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr
      (show n ∈ f ⁻¹' {f n} from rfl)))
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    unfold q
    rw [PMF.geometric_apply, ENNReal.ofReal_pos]
    positivity

omit [StandardBorelSpace Θ] [StandardBorelSpace X] [StandardBorelSpace T] in
private lemma channel_data_processing (μ : Measure Θ) [IsFiniteMeasure μ]
    (P : Kernel Θ X) [IsMarkovKernel P] (K : Kernel X T) [IsMarkovKernel K] :
    measureMutualInfo (μ ⊗ₘ (K ∘ₖ P)) ≤ measureMutualInfo (μ ⊗ₘ P) := by
  simp only [measureMutualInfo, Measure.fst_compProd, Measure.snd_compProd]
  rw [← Measure.parallelComp_comp_compProd, ← Measure.comp_assoc, Measure.prod_comp_right]
  exact InformationTheory.klDiv_comp_right_le _ _ _

omit [StandardBorelSpace Θ] [StandardBorelSpace X] [StandardBorelSpace T] in
/-- Sufficiency implies preservation of information for every prior on
arbitrary measurable spaces, without a common dominating measure. -/
theorem IsSufficientStatistic.measureMutualInfo_eq
    {P : Kernel Θ X} [IsMarkovKernel P] {K : Kernel X T} [IsMarkovKernel K]
    (h : IsSufficientStatistic P K) (μ : Measure Θ) [IsFiniteMeasure μ] :
    measureMutualInfo (μ ⊗ₘ P) = measureMutualInfo (μ ⊗ₘ (K ∘ₖ P)) := by
  obtain ⟨R, hR, hr⟩ := h.exists_comp_eq
  have he : R ∘ₖ (K ∘ₖ P) = P := by
    ext θ : 1
    exact hr θ
  exact le_antisymm (by simpa only [he] using channel_data_processing μ (K ∘ₖ P) R)
    (channel_data_processing μ P K)

/-- Theorem 3.9 with dominated output laws. The joint law in the middle two
conditions lists the parameter, statistic and original observation in that order.
All four conditions refer to the same experiment and statistic. -/
theorem isSufficientStatistic_tfae [Nonempty Θ] [Nonempty X]
    (P : Kernel Θ X) [IsMarkovKernel P] (K : Kernel X T) [IsMarkovKernel K]
    {ν : Measure T} [SFinite ν] (hν : ∀ θ, K ∘ₘ P θ ≪ ν) :
    let J := (P ⊗ₖ K.prodMkLeft Θ).map Prod.swap
    let t := (Prod.fst ∘ Prod.snd : Θ × T × X → T)
    let x := (Prod.snd ∘ Prod.snd : Θ × T × X → X)
    List.TFAE [
      IsSufficientStatistic P K,
      ∀ μ : Measure Θ, ∀ [IsProbabilityMeasure μ],
        Prod.fst ⟂ᵢ[t, measurable_fst.comp measurable_snd; μ ⊗ₘ J] x,
      ∀ μ : Measure Θ, ∀ [IsProbabilityMeasure μ],
        measureCondMutualInfo ((μ ⊗ₘ J).map t)
          (condDistrib (fun w => (w.1, x w)) t (μ ⊗ₘ J)) = 0,
      ∀ μ : Measure Θ, ∀ [IsProbabilityMeasure μ],
        measureMutualInfo (μ ⊗ₘ P) = measureMutualInfo (μ ⊗ₘ (K ∘ₖ P))] := by
  intro J t x
  have : IsMarkovKernel J := Kernel.IsMarkovKernel.map _ measurable_swap
  have hj (θ) : J θ = (P θ ⊗ₘ K).map Prod.swap := by
    unfold J
    rw [Kernel.map_apply _ measurable_swap, Kernel.compProd_apply_eq_compProd_sectR]
    rfl
  have hr (μ : Measure Θ) [IsProbabilityMeasure μ] :
      Prod.fst ⟂ᵢ[t, measurable_fst.comp measurable_snd; μ ⊗ₘ J] x ↔
        ∃ R : Kernel T X, IsMarkovKernel R ∧
          ∀ᵐ θ ∂μ, (K ∘ₘ P θ) ⊗ₘ R = (P θ ⊗ₘ K).map Prod.swap := by
    have h := condIndepFun_iff_common_reverse μ J
    dsimp only at h
    simpa only [hj, Measure.fst_map_swap, Measure.snd_compProd, eq_comm] using h
  tfae_have 1 → 2 := by
    rintro ⟨R, hR, he⟩ μ _
    exact (hr μ).mpr ⟨R, hR, Filter.Eventually.of_forall he⟩
  tfae_have 2 ↔ 3 := by
    exact forall_congr' fun μ => forall_congr' fun _ =>
      (measureCondMutualInfo_eq_zero_iff_condIndepFun (P := μ ⊗ₘ J)
        (measurable_fst.comp measurable_snd) measurable_fst
        (measurable_snd.comp measurable_snd)).symm
  tfae_have 2 → 4 := by
    intro h μ _
    exact (measureMutualInfo_statistic_eq_iff μ P K).mpr (.inr ((hr μ).mp (h μ)))
  tfae_have 4 → 1 := by
    intro h
    refine IsSufficientStatistic.of_countable hν fun s hs => ?_
    obtain ⟨μ, hμ, hm, hp⟩ := prior_on_countable s hs (K ∘ₖ P)
    obtain ⟨R, hR, hRμ⟩ := ((measureMutualInfo_statistic_eq_iff μ P K).mp (h μ)).resolve_left hm
    refine ⟨R, hR, fun i => ?_⟩
    by_contra hn
    exact hp i i.property (measure_mono_null (Set.singleton_subset_iff.mpr hn) (ae_iff.mp hRμ))
  tfae_finish

end Cslib.Probability
