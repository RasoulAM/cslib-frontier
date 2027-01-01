/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.Divergence.Product
import CslibFrontier.Probability.PMF.Coin
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Divergence from product laws

Replacing one factor of the reference law by the corresponding marginal
removes exactly one divergence summand. This argument uses addition only,
including when the divergence is infinite.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 2.16(c), p. 33.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

private lemma llr_prod_fst {P : Measure (A × B)} {μ : Measure A} {ν : Measure B}
    [IsFiniteMeasure P] [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (ha : P ≪ μ.prod ν) (hf : P.fst ≪ μ) :
    P ≪ P.fst.prod ν ∧
      llr P (μ.prod ν) =ᵐ[P] (llr P.fst μ) ∘ Prod.fst + llr P (P.fst.prod ν) := by
  have hm : Measurable (fun z : A × B => P.fst.rnDeriv μ z.1) :=
    (Measure.measurable_rnDeriv P.fst μ).comp measurable_fst
  have hd : P.fst.prod ν = (μ.prod ν).withDensity (fun z => P.fst.rnDeriv μ z.1) := by
    rw [← prod_withDensity_left (Measure.measurable_rnDeriv _ _),
      Measure.withDensity_rnDeriv_eq _ _ hf]
  have hp := ae_of_ae_map (μ := P) measurable_fst.aemeasurable (Measure.rnDeriv_pos hf)
  have h : P ≪ P.fst.prod ν := by
    rw [hd]
    intro t ht
    rw [withDensity_apply_eq_zero hm] at ht
    rw [measure_eq_zero_iff_ae_notMem] at ht ⊢
    filter_upwards [hp, ht.filter_mono ha.ae_le] with z hz hzt
    exact fun hmem => hzt ⟨hz.ne', hmem⟩
  refine ⟨h, ?_⟩
  have hr : (P.fst.prod ν).rnDeriv (μ.prod ν) =ᵐ[μ.prod ν] fun z => P.fst.rnDeriv μ z.1 := by
    rw [hd]
    exact Measure.rnDeriv_withDensity _ hm
  filter_upwards [ha.ae_eq (Measure.rnDeriv_mul_rnDeriv h), ha.ae_eq hr, hp,
    Measure.rnDeriv_pos h, (Measure.rnDeriv_ne_top P (P.fst.prod ν)).filter_mono h.ae_le,
    ae_of_ae_map (μ := P) measurable_fst.aemeasurable
      ((Measure.rnDeriv_ne_top P.fst μ).filter_mono hf.ae_le)] with z hz hrz hpz hqz hn ht
  simp only [llr_def, Pi.add_apply, Function.comp_apply, ← hz, Pi.mul_apply, hrz,
    ENNReal.toReal_mul]
  erw [Real.log_mul (ENNReal.toReal_pos hqz.ne' hn).ne'
    (ENNReal.toReal_pos hpz.ne' ht).ne', add_comm]
  rfl

/-- Splitting off the divergence of the first marginal from a product reference.
The second factor has unit mass. The joint and the first reference need only be finite. -/
theorem klDiv_prod_eq_add_fst (P : Measure (A × B)) (μ : Measure A) (ν : Measure B)
    [IsFiniteMeasure P] [IsFiniteMeasure μ] [IsProbabilityMeasure ν] :
    klDiv P (μ.prod ν) = klDiv P.fst μ + klDiv P (P.fst.prod ν) := by
  have hle : klDiv P.fst μ ≤ klDiv P (μ.prod ν) := by
    simpa [Measure.fst] using klDiv_map_le P (μ.prod ν) measurable_fst
  by_cases ht : klDiv P.fst μ = ⊤
  · simp [ht, top_unique (ht ▸ hle : ⊤ ≤ klDiv P (μ.prod ν))]
  obtain ⟨hf, hi⟩ := klDiv_ne_top_iff.mp ht
  by_cases ha : P ≪ μ.prod ν
  · obtain ⟨h, he⟩ := llr_prod_fst ha hf
    -- The marginal log likelihood is integrable by data processing. Subtracting
    -- it preserves integrability even when the remaining divergence is infinite.
    have hj := hi.comp_measurable (μ := P) measurable_fst
    by_cases hk : Integrable (llr P (P.fst.prod ν)) P
    · have hi' := (hj.add hk).congr he.symm
      apply (ENNReal.toReal_eq_toReal_iff' (klDiv_ne_top ha hi')
        (ENNReal.add_ne_top.mpr ⟨ht, klDiv_ne_top h hk⟩)).mp
      erw [ENNReal.toReal_add ht (klDiv_ne_top h hk), toReal_klDiv ha hi',
        toReal_klDiv hf hi, toReal_klDiv h hk, integral_congr_ae he, integral_add hj hk,
        Measure.fst, integral_map measurable_fst.aemeasurable
          (measurable_llr _ _).aestronglyMeasurable]
      have hm (ρ : Measure A) : ρ.prod ν Set.univ = ρ Set.univ := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := ν), mul_one]
      simp only [Measure.real, hm, Function.comp_apply]
      ring
    have hni : ¬ Integrable (llr P (μ.prod ν)) P := by
      intro hu
      exact hk (by simpa using ((hu.congr he).sub hj))
    simp [klDiv_of_not_integrable hk, klDiv_of_not_integrable hni]
  have hn : ¬ P ≪ P.fst.prod ν := fun h =>
    ha (h.trans (hf.prod Measure.AbsolutelyContinuous.rfl))
  simp [klDiv_of_not_ac ha, klDiv_of_not_ac hn]

variable {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]

private theorem klDiv_pi_replace {β : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (β i)]
    (P : Measure (∀ i, β i)) [IsProbabilityMeasure P]
    (μ ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)]
    (i : Fin (n + 1)) (hi : ν i = P.map (Function.eval i)) (he : ∀ j, j ≠ i → μ j = ν j) :
    klDiv P (Measure.pi μ) = klDiv (P.map (Function.eval i)) (μ i) + klDiv P (Measure.pi ν) := by
  let e := MeasurableEquiv.piFinSuccAbove β i
  have : IsProbabilityMeasure (P.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hf : (P.map e).fst = P.map (Function.eval i) := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    rfl
  have hr : (fun j => μ (i.succAbove j)) = fun j => ν (i.succAbove j) :=
    funext fun j => he _ (Fin.succAbove_ne _ _)
  rw [← klDiv_map_measurableEmbedding e.measurableEmbedding P (Measure.pi μ),
    ← klDiv_map_measurableEmbedding e.measurableEmbedding P (Measure.pi ν)]
  unfold e
  rw [(measurePreserving_piFinSuccAbove μ i).map_eq,
    (measurePreserving_piFinSuccAbove ν i).map_eq, klDiv_prod_eq_add_fst, hr, hi]
  unfold e at hf
  rw [hf]

/-- The divergence from a product is the total correlation plus the sum of
marginal divergences, even when either term is infinite (2.27). -/
theorem klDiv_pi_eq_add_sum (P : Measure (∀ i, α i)) [IsProbabilityMeasure P]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] :
    klDiv P (Measure.pi μ) = klDiv P (Measure.pi fun i => P.map (Function.eval i)) +
      ∑ i, klDiv (P.map (Function.eval i)) (μ i) := by
  cases n with
  | zero =>
    have he : μ = fun i => P.map (Function.eval i) := funext fun i => Fin.elim0 i
    simp [he]
  | succ n =>
    let M := fun (s : Finset (Fin (n + 1))) (i : Fin (n + 1)) =>
      if i ∈ s then P.map (Function.eval i) else μ i
    have hM (s) : ∀ i, IsProbabilityMeasure (M s i) := by
      intro i
      unfold M
      split
      · exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr
          inferInstance
      · infer_instance
    have h (s) : klDiv P (Measure.pi μ) = klDiv P (Measure.pi (M s)) +
        ∑ i ∈ s, klDiv (P.map (Function.eval i)) (μ i) := by
      induction s using Finset.induction_on with
      | empty => simp [M]
      | @insert i s hi ih =>
        have hstep := klDiv_pi_replace P (M s) (M (insert i s)) i (by simp [M])
          (fun j hj => by simp [M, hj])
        rw [ih, hstep, Finset.sum_insert hi, show M s i = μ i from ite_eq_right hi,
          add_comm (klDiv _ (μ i)), add_assoc]
    simpa [M] using h Finset.univ

/-- Equality in (2.27) requires independence only for a finite marginal sum. -/
theorem klDiv_pi_eq_sum_iff (P : Measure (∀ i, α i)) [IsProbabilityMeasure P]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] :
    klDiv P (Measure.pi μ) = ∑ i, klDiv (P.map (Function.eval i)) (μ i) ↔
      (∑ i, klDiv (P.map (Function.eval i)) (μ i)) = ⊤ ∨
      P = Measure.pi (fun i => P.map (Function.eval i)) := by
  have : ∀ i, IsProbabilityMeasure (P.map (Function.eval i)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  rw [klDiv_pi_eq_add_sum]
  by_cases h : (∑ i, klDiv (P.map (Function.eval i)) (μ i)) = ⊤
  · simp [h]
  · rw [or_iff_right h, ← klDiv_eq_zero_iff]
    simpa only [zero_add] using ENNReal.add_left_inj h
      (b := klDiv P (Measure.pi fun i => P.map (Function.eval i))) (c := 0)

private def splitLast (α : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (α i)] :
    (∀ i, α i) ≃ᵐ (∀ j : Fin n, α j.castSucc) × α (Fin.last n) where
  toEquiv := (Fin.snocEquiv α).symm.trans (Equiv.prodComm _ _)
  measurable_toFun := (Measurable.of_eval fun j => measurable_pi_apply j.castSucc).prodMk
    (measurable_pi_apply _)
  measurable_invFun := by
    apply Measurable.of_eval
    intro i
    change Measurable fun p : (∀ j : Fin n, α j.castSucc) × α (Fin.last n) =>
      Fin.snoc p.1 p.2 i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact measurable_snd
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply _).comp measurable_fst

/-- Full divergence chain rule (2.26) for arbitrary versions of the conditional
laws of each coordinate given the preceding coordinates. The two factorization
hypotheses express precisely that the kernels disintegrate the prefix laws. Each
step needs a countable prefix space or a countably generated next coordinate. -/
theorem klDiv_eq_sum_conditional
    [hc : ∀ i : Fin n, MeasurableSpace.CountableOrCountablyGenerated
      (∀ j : Fin i.val, α (Fin.castLE i.isLt.le j)) (α i)]
    (P Q : Measure (∀ i, α i))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K L : ∀ i : Fin n, Kernel (∀ j : Fin i.val, α (Fin.castLE i.isLt.le j)) (α i))
    [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (L i)]
    (hK : ∀ i, P.map (fun x => (Fin.take i.val i.isLt.le x, x i)) =
      P.map (Fin.take i.val i.isLt.le) ⊗ₘ K i)
    (hL : ∀ i, Q.map (fun x => (Fin.take i.val i.isLt.le x, x i)) =
      Q.map (Fin.take i.val i.isLt.le) ⊗ₘ L i) :
    klDiv P Q = ∑ i, ∫⁻ x, klDiv (K i x) (L i x) ∂P.map (Fin.take i.val i.isLt.le) := by
  induction n with
  | zero =>
    have he : P = Q := by
      ext s hs
      rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · simp [h]
      · have hu : s = Set.univ := Set.eq_univ_of_forall fun y =>
          (show x = y from funext fun i => i.elim0) ▸ hx
        simp [hu]
    simp [he]
  | succ n ih =>
    let g := fun x : ∀ i, α i => fun j : Fin n => x j.castSucc
    have hg : Measurable g := Measurable.of_eval fun j => measurable_pi_apply j.castSucc
    have : IsProbabilityMeasure (P.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (Q.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
    have ht (i : Fin n) : Measurable (Fin.take (α := fun j : Fin n => α j.castSucc)
        i.val i.isLt.le) := Measurable.of_eval fun _ => measurable_pi_apply _
    have : ∀ i : Fin n, MeasurableSpace.CountableOrCountablyGenerated
        (∀ j : Fin i.val, α (Fin.castLE i.isLt.le j).castSucc) (α i.castSucc) :=
      fun i => hc i.castSucc
    have : MeasurableSpace.CountableOrCountablyGenerated (∀ j : Fin n, α j.castSucc)
        (α (Fin.last n)) := hc (Fin.last n)
    have hs := ih (α := fun j : Fin n => α j.castSucc) (P.map g) (Q.map g)
      (fun i => K i.castSucc) (fun i => L i.castSucc)
      (fun i => by
        rw [Measure.map_map ((ht i).prodMk (measurable_pi_apply i)) hg, Measure.map_map (ht i) hg]
        exact hK i.castSucc)
      (fun i => by
        rw [Measure.map_map ((ht i).prodMk (measurable_pi_apply i)) hg, Measure.map_map (ht i) hg]
        exact hL i.castSucc)
    have hp : P.map (splitLast α) = P.map g ⊗ₘ K (Fin.last n) := hK (Fin.last n)
    have hq : Q.map (splitLast α) = Q.map g ⊗ₘ L (Fin.last n) := hL (Fin.last n)
    rw [← klDiv_map_measurableEmbedding (splitLast α).measurableEmbedding, hp, hq,
      klDiv_compProd_eq_add_lintegral, hs, Fin.sum_univ_castSucc]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_map (ht i) hg]
    rfl

-- A fair bit copied twice is dependent. Both divergences in (2.27) are infinite
-- against a product concentrated at the all-false tuple.
private example :
    ∃ P : Measure (Fin 2 → Bool), IsProbabilityMeasure P ∧
      klDiv P (Measure.pi fun _ => Measure.dirac false) =
        (∑ i, klDiv (P.map (Function.eval i)) (Measure.dirac false)) ∧
      P ≠ Measure.pi (fun i => P.map (Function.eval i)) := by
  let π := (PMF.coin ⟨1 / 2, by constructor <;> norm_num⟩).toMeasure
  have hp (b : Bool) : π {b} ≠ 0 := by
    unfold π
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.coin_apply]
    cases b <;> norm_num
  let g := fun b : Bool => fun _ : Fin 2 => b
  have hg : Measurable g := by fun_prop
  let P := π.map g
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr
    inferInstance
  have he (i : Fin 2) : P.map (Function.eval i) = π := by
    rw [show P = π.map g from rfl, Measure.map_map (measurable_pi_apply i) hg]
    exact Measure.map_id
  refine ⟨P, inferInstance, (klDiv_pi_eq_sum_iff P (fun _ => Measure.dirac false)).mpr
    (Or.inl ?_), ?_⟩
  · have hn : ¬ π ≪ Measure.dirac false :=
      fun h => hp true (h (by simp : Measure.dirac false {true} = 0))
    simp [he, klDiv_of_not_ac hn]
  · simp_rw [he]
    intro h
    let y : Fin 2 → Bool := ![false, true]
    have hz : g ⁻¹' {y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b hb => by
      change g b = y at hb
      have h0 : b = false := congrFun hb 0
      have h1 : b = true := congrFun hb 1
      exact Bool.false_ne_true (h0.symm.trans h1)
    have ha := congrArg (fun μ : Measure (Fin 2 → Bool) => μ {y}) h
    change π.map g {y} = _ at ha
    rw [Measure.map_apply hg (measurableSet_singleton _), hz, measure_empty] at ha
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hp (y i)))
      ((Measure.pi_singleton _ _).symm.trans ha.symm)

end Cslib.Probability
