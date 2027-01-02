/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import CslibFrontier.Foundations.MeasureTheory.Constructions.Analytic
import Mathlib.Probability.Kernel.Posterior
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Sufficient statistics

A single reverse channel must recover the joint law for every parameter.
No prior or measurable space on parameters is required.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, pp. 54–55, Definition 3.8 and Theorem 3.10.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Θ X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

-- Both instances restrict the domain. Without them a zero forward kernel makes
-- both joints vanish, so the equation alone would allow a vacuous statistic.
/-- For a family of probability laws, a Markov kernel is a sufficient statistic
if one conditional law of the input given the statistic works for every
parameter [PolyanskiyWu2025, Definition 3.8]. -/
@[expose, nolint unusedArguments]
def IsSufficientStatistic (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (K : Kernel X T) [IsMarkovKernel K] : Prop :=
  ∃ R : Kernel T X, IsMarkovKernel R ∧
    ∀ θ, (K ∘ₘ P θ) ⊗ₘ R = (P θ ⊗ₘ K).map Prod.swap

/-- Simulation from the statistic alone recovers the original experiment. -/
theorem IsSufficientStatistic.exists_comp_eq {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {K : Kernel X T} [IsMarkovKernel K] (h : IsSufficientStatistic P K) :
    ∃ R : Kernel T X, IsMarkovKernel R ∧ ∀ θ, R ∘ₘ K ∘ₘ P θ = P θ := by
  obtain ⟨R, hR, he⟩ := h
  refine ⟨R, hR, fun θ => ?_⟩
  rw [← Measure.snd_compProd, he, Measure.snd_map_swap, Measure.fst_compProd]

/-- A measurable embedding loses no information. -/
theorem isSufficientStatistic_of_embedding (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    {f : X → T} (hf : MeasurableEmbedding f) [Nonempty X] :
    IsSufficientStatistic P (Kernel.deterministic f hf.measurable) := by
  obtain ⟨g, hg, hgf⟩ := hf.exists_measurable_extend measurable_id (fun _ => inferInstance)
  refine ⟨Kernel.deterministic g hg, inferInstance, fun θ => ?_⟩
  rw [Measure.compProd_deterministic, Measure.compProd_deterministic,
    Measure.deterministic_comp_eq_map hf.measurable, Measure.map_map (by fun_prop) hf.measurable,
    Measure.map_map measurable_swap (by fun_prop)]
  simp [Function.comp_def, show ∀ x, g (f x) = x from congrFun hgf]

private lemma finite_mixture (μ : Measure X) [SFinite μ] (p : Θ → X → ℝ≥0∞)
    (hp : ∀ θ, Measurable (p θ)) (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (he : ∀ θ, P θ = μ.withDensity (p θ)) :
    ∃ (s : Set Θ) (_ : s.Countable) (w : s → ℝ≥0∞),
      let Q := Measure.sum fun i : s => w i • P i
      IsFiniteMeasure Q ∧ ∀ θ, P θ ≪ Q := by
  classical
  let U := fun θ => {x | p θ x ≠ 0}
  obtain ⟨D, hD, hc, hd⟩ := μ.exists_ae_subset_biUnion_countable (C := Set.range U) (by
    rintro _ ⟨θ, rfl⟩
    exact (measurableSet_eq_fun (hp θ) measurable_const).compl)
  have := hc.to_subtype
  choose u hu using (fun d : D => show ∃ θ, U θ = d.val from hD d.property)
  let s := Set.range u
  have hs := Set.countable_range u
  have := hs.to_subtype
  obtain ⟨w, hw, hw'⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable
    (ε := ⊤) ENNReal.top_ne_zero (fun _ : s => 1) (by simp)
  refine ⟨s, hs, fun i => w i, ⟨?_⟩, fun θ => ?_⟩
  · simpa [Measure.sum_apply] using hw'
  intro t ht
  rw [Measure.sum_apply_of_countable] at ht
  have hz (i : s) : ∀ᵐ x ∂μ, p i x ≠ 0 → x ∉ t := by
    rw [← ae_withDensity_iff (hp i), ← he]
    have h0 := tsum_eq_zero_iff.mp ht i
    simpa [ae_iff, (hw i).ne'] using h0
  rw [← compl_mem_ae_iff, he]
  apply (ae_withDensity_iff (hp θ)).mpr
  filter_upwards [hd _ (Set.mem_range_self θ), ae_all_iff.mpr hz] with x hx hx'
  intro h
  obtain ⟨d, hd', hxd⟩ := Set.mem_sUnion.mp (hx h)
  apply hx' ⟨u ⟨d, hd'⟩, Set.mem_range_self _⟩
  change x ∈ U (u ⟨d, hd'⟩)
  rwa [hu]

private lemma tilt_statistic {Q : Measure X} [IsFiniteMeasure Q]
    {f : X → T} (hf : Measurable f) {R : Kernel T X}
    (h : Q.map f ⊗ₘ R = Q.map fun x => (f x, x)) {g : T → ℝ≥0∞} (hg : Measurable g) :
    (Q.map f).withDensity g ⊗ₘ R =
      (Q.withDensity (g ∘ f)).map fun x => (f x, x) := by
  rw [Measure.withDensity_compProd hg, h]
  refine Measure.ext_of_lintegral _ fun l hl => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun z : T × X => g z.1) from hg.comp measurable_fst) hl,
    lintegral_map (by fun_prop) (by fun_prop), lintegral_map hl (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (hg.comp hf) (by fun_prop)]
  rfl

private lemma reweight {ν : Measure X} {G H : X → ℝ≥0∞}
    (hg : Measurable G) (hh : Measurable H)
    (h : ν.withDensity G ≪ ν.withDensity H) [IsFiniteMeasure (ν.withDensity H)] :
    (ν.withDensity H).withDensity (G / H) = ν.withDensity G := by
  rw [← withDensity_mul ν hh (hg.div hh)]
  apply withDensity_congr_ae
  have hp : ∀ᵐ x ∂ν.withDensity G, H x ≠ 0 :=
    h.ae_le ((ae_withDensity_iff hh).mpr (Filter.Eventually.of_forall fun _ => id))
  filter_upwards [(ae_withDensity_iff hg).mp hp,
    ae_lt_top hh (isFiniteMeasure_withDensity_iff.mp inferInstance)] with x hx ht
  by_cases hz : H x = 0
  · simp [hz, not_ne_iff.mp (mt hx (not_not.mpr hz))]
  exact ENNReal.mul_div_cancel hz ht.ne

/-- Fisher factorization for s-finite domination [PolyanskiyWu2025, Theorem 3.10].
Each density agrees almost everywhere with a common factor times a function of
the statistic. The exceptional set may depend on the parameter. The common
dominator is s-finite and the family admits densities with respect to it.
Both conditions hold for absolute continuity under σ-finite domination. -/
theorem isSufficientStatistic_iff_factorization [StandardBorelSpace X] [Nonempty X]
    (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] [∀ θ, (P θ).HaveLebesgueDecomposition μ]
    (hp : ∀ θ, P θ ≪ μ)
    {f : X → T} (hf : Measurable f) :
    IsSufficientStatistic P (Kernel.deterministic f hf) ↔
      ∃ (h : X → ℝ≥0∞) (g : Θ → T → ℝ≥0∞), Measurable h ∧
        ∀ θ, Measurable (g θ) ∧ P θ = μ.withDensity (h * (g θ ∘ f)) := by
  simp only [IsSufficientStatistic, Measure.deterministic_comp_eq_map hf,
    Measure.compProd_deterministic hf,
    Measure.map_map measurable_swap (show Measurable (fun x => (x, f x)) by fun_prop),
    show Prod.swap ∘ (fun x => (x, f x)) = (fun x => (f x, x)) from rfl]
  constructor
  · rintro ⟨R, hR, hr⟩
    obtain ⟨s, hs, w, hQ, hdom⟩ := finite_mixture μ (fun θ => (P θ).rnDeriv μ)
      (fun θ => Measure.measurable_rnDeriv _ _) P
      (fun θ => (Measure.withDensity_rnDeriv_eq _ _ (hp θ)).symm)
    have := hs.to_subtype
    let Q := Measure.sum fun i : s => w i • P i
    have hq : Q ≪ μ := Measure.absolutelyContinuous_sum_left fun i =>
      (hp i).smul_left _
    have he : Q.map f ⊗ₘ R = Q.map fun x => (f x, x) := by
      unfold Q
      rw [Measure.map_sum hf.aemeasurable, Measure.compProd_sum_left,
        Measure.map_sum (by fun_prop)]
      congr 1
      funext i
      rw [Measure.map_smul _ hf.aemeasurable, Measure.compProd_smul_left,
        Measure.map_smul _ (by fun_prop), hr]
    refine ⟨Q.rnDeriv μ, fun θ => ((P θ).map f).rnDeriv (Q.map f),
      Measure.measurable_rnDeriv _ _, fun θ => ⟨Measure.measurable_rnDeriv _ _, ?_⟩⟩
    have hg := Measure.measurable_rnDeriv ((P θ).map f) (Q.map f)
    have hh := tilt_statistic hf he hg
    rw [Measure.withDensity_rnDeriv_eq _ _ ((hdom θ).map hf), hr] at hh
    rw [withDensity_mul μ (Measure.measurable_rnDeriv _ _) (hg.comp hf),
      Measure.withDensity_rnDeriv_eq _ _ hq]
    have h' := congrArg Measure.snd hh
    rw [Measure.snd_map_prodMk hf measurable_id', Measure.snd_map_prodMk hf measurable_id'] at h'
    change (P θ).map id = Measure.map id _ at h'
    rw [Measure.map_id, Measure.map_id] at h'
    exact h'
  · rintro ⟨h, g, hm, hg⟩
    let ν := μ.withDensity h
    have he (θ) : P θ = ν.withDensity (g θ ∘ f) := by
      rw [(hg θ).2, withDensity_mul μ hm ((hg θ).1.comp hf)]
    obtain ⟨s, hs, w, hQ, hdom⟩ := finite_mixture ν (fun θ => g θ ∘ f)
      (fun θ => (hg θ).1.comp hf) P he
    have := hs.to_subtype
    let Q := Measure.sum fun i : s => w i • P i
    let G := ∑' i : s, w i • g i
    have hG : Measurable G := by
      unfold G
      simp_rw [show (∑' i : s, w i • g i) = (fun t => ∑' i : s, (w i • g i) t) by
        funext t; rw [ENNReal.tsum_apply]]
      exact Measurable.tsum fun i : s => (hg i).1.const_smul (w i)
    have hq : Q = ν.withDensity (G ∘ f) := by
      have hu : G ∘ f = ∑' i : s, w i • (g i ∘ f) := by
        ext x
        simp [G, ENNReal.tsum_apply]
      rw [hu, withDensity_tsum (fun i : s => ((hg i).1.comp hf).const_smul (w i))]
      unfold Q
      congr 1
      funext i
      rw [withDensity_smul _ ((hg i).1.comp hf), he]
    let R := (Kernel.deterministic f hf)†Q
    have hr : Q.map f ⊗ₘ R = Q.map fun x => (f x, x) := by
      rw [← Measure.deterministic_comp_eq_map hf, compProd_posterior_eq_map_swap,
        Measure.compProd_deterministic, Measure.map_map measurable_swap (by fun_prop)]
      rfl
    refine ⟨R, inferInstance, fun θ => ?_⟩
    have ht := tilt_statistic hf hr ((hg θ).1.div hG)
    have hu : Q.withDensity ((g θ / G) ∘ f) = P θ := by
      have hn : P θ ≪ Q := hdom θ
      rw [hq, he] at hn ⊢
      have : IsFiniteMeasure (ν.withDensity (G ∘ f)) := hq ▸ hQ
      exact reweight ((hg θ).1.comp hf) (hG.comp hf) hn
    rw [hu] at ht
    have hh := congrArg Measure.fst ht
    rw [Measure.fst_compProd, Measure.fst_map_prodMk hf measurable_id'] at hh
    rwa [hh] at ht

open MeasurableSpace Cardinal in
/-- Counting measure on the graph of a non-Borel indicator gives a counterexample to
unrestricted domination in [PolyanskiyWu2025, Theorem 3.10]. The densities
factor through the first coordinate. Even though every prior admits a
measurable realization and a reverse kernel almost everywhere, no one reverse
works at every point. This additional observation concerns a family of laws
which is not itself a Borel kernel in the parameter. -/
theorem exists_factorization_not_sufficient :
    let B := ℕ → ℕ
    let K : Kernel (B × Bool) B := Kernel.deterministic Prod.fst measurable_fst
    ∃ (P : B → Measure (B × Bool)) (μ : Measure (B × Bool))
      (_ : ∀ t, IsProbabilityMeasure (P t)),
      (∀ t, P t = μ.withDensity (({t} : Set B).indicator (fun _ => (1 : ℝ≥0∞)) ∘ Prod.fst)) ∧
      (∀ π : Measure B, ∀ [IsProbabilityMeasure π], ∃ (Q : Kernel B (B × Bool))
        (_ : IsMarkovKernel Q), (∀ᵐ t ∂π, Q t = P t) ∧ IsSufficientStatistic Q K) ∧
      ¬ IsSufficientStatistic P K := by
  classical
  intro B K
  obtain ⟨S, ha, hS⟩ := Cslib.ForMathlib.MeasureTheory.exists_analyticSet_not_measurableSet
  let P := fun t => Measure.dirac (t, decide (t ∈ S))
  refine ⟨P, Measure.sum P, fun t => inferInstanceAs (IsProbabilityMeasure (Measure.dirac _)),
    fun t => ?_, ?_, ?_⟩
  · rw [withDensity_sum]
    ext U hU
    rw [Measure.sum_apply _ hU, tsum_eq_single t]
    · simp [P, dirac_withDensity]
    intro i hi
    simp [P, dirac_withDensity, hi]
  · intro π _
    let U := toMeasurable π S
    let g : B → B × Bool := fun t => (t, if t ∈ U then true else false)
    have hg : Measurable g := measurable_id.prodMk
      (Measurable.ite (measurableSet_toMeasurable π S) measurable_const measurable_const)
    let Q := Kernel.deterministic g hg
    refine ⟨Q, inferInstance, ?_, Q, inferInstance, fun t => ?_⟩
    · have hm := Cslib.ForMathlib.MeasureTheory.AnalyticSet.nullMeasurableSet ha π
      filter_upwards [hm.toMeasurable_ae_eq] with t ht
      change t ∈ U ↔ t ∈ S at ht
      simp [Q, Kernel.deterministic_apply, P, g, ht]
    simp [Q, K, Kernel.deterministic_apply, Measure.deterministic_comp_eq_map,
      Measure.compProd_deterministic, g]
  intro hs
  obtain ⟨R, hR, hr⟩ := hs.exists_comp_eq
  have he (t) : R t = P t := by
    have ht := hr t
    simp only [P, K, Measure.deterministic_comp_eq_map, Measure.map_dirac] at ht
    exact (Measure.dirac_bind R.measurable t).symm.trans ht
  apply hS
  have hm := R.measurable_coe (show MeasurableSet (Prod.snd ⁻¹' {true} : Set (B × Bool))
    from measurable_snd (measurableSet_singleton _))
  convert measurableSet_eq_fun hm (measurable_const (a := 1)) using 1
  ext t
  simp [he, P, Measure.dirac_apply, Set.indicator]

/-- If the output laws are dominated by an s-finite measure, a common reverse
channel on each countable subfamily suffices. A single countable subfamily
determines the joint measure under every output law. -/
theorem IsSufficientStatistic.of_countable
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {K : Kernel X T} [IsMarkovKernel K] {ν : Measure T} [SFinite ν]
    (hν : ∀ θ, K ∘ₘ P θ ≪ ν)
    (h : ∀ s : Set Θ, s.Countable → IsSufficientStatistic (fun i : s => P i) K) :
    IsSufficientStatistic P K := by
  obtain ⟨μ, hμ, hνμ, _⟩ := exists_isFiniteMeasure_absolutelyContinuous ν
  obtain ⟨s, hs, w, hQ, hd⟩ := finite_mixture μ (fun θ => (K ∘ₘ P θ).rnDeriv μ)
    (fun θ => Measure.measurable_rnDeriv _ _) (fun θ => K ∘ₘ P θ)
    (fun θ => (Measure.withDensity_rnDeriv_eq _ _ ((hν θ).trans hνμ)).symm)
  have := hs.to_subtype
  obtain ⟨R, hR, hr⟩ := h s hs
  refine ⟨R, hR, fun θ => ?_⟩
  obtain ⟨L, hL, hl⟩ := h (insert θ s) (hs.insert θ)
  let Q := Measure.sum fun i : s => w i • (K ∘ₘ P i)
  have he : Q ⊗ₘ R = Q ⊗ₘ L := by
    simp only [Q, Measure.compProd_sum_left, Measure.compProd_smul_left]
    congr 1
    funext i
    rw [hr i, hl ⟨i, Set.mem_insert_of_mem θ i.property⟩]
  refine Eq.trans ?_ (hl ⟨θ, by simp⟩)
  rw [← Measure.withDensity_rnDeriv_eq _ Q (hd θ),
    Measure.withDensity_compProd (Measure.measurable_rnDeriv _ _),
    Measure.withDensity_compProd (Measure.measurable_rnDeriv _ _), he]

end Cslib.Probability
