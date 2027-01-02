/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Probability.Independence.Conditional
import CslibFrontier.Foundations.Analysis.ENNRealAdd
import CslibFrontier.Foundations.MeasureTheory.MeasurableSpace.Embedding
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.Divergence.Product
import CslibFrontier.Probability.MutualInformation.Projection
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Conditional information

Given a law for the conditioning variable and a joint kernel for the other
two, compare each conditional law to its own product of marginals. The
information chain rule then follows by splitting a product divergence inside
the integral, without subtracting possibly infinite quantities.

The equivalence with conditional independence and both data-processing
bounds use a standard Borel sample space as well as standard Borel targets.
The kernel statements use only the indicated countability assumptions.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, pp. 50–52,
  Definition 3.6 and Theorem 3.7. See also equation (4.6), p. 69.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (κ : Kernel X (Y × Z))

/-- Information in nats between the two outputs of a conditional joint law,
averaged over the conditioning variable. -/
@[expose] noncomputable def measureCondMutualInfo : ℝ≥0∞ :=
  ∫⁻ x, measureMutualInfo (κ x) ∂μ

open MeasurableSpace

/-- Conditional mutual information is the divergence from the law obtained by
drawing the outputs independently given the same input. The integral identity
also holds for finite input measures and finite kernels. -/
theorem measureCondMutualInfo_eq_klDiv [CountableOrCountablyGenerated X (Y × Z)]
    [IsFiniteMeasure μ] [IsFiniteKernel κ] :
    measureCondMutualInfo μ κ = klDiv (μ ⊗ₘ κ) (μ ⊗ₘ (κ.fst ×ₖ κ.snd)) := by
  rw [klDiv_compProd_right_eq_lintegral]
  simp only [measureCondMutualInfo, measureMutualInfo, Kernel.prod_apply,
    Kernel.fst_apply, Kernel.snd_apply, Measure.fst, Measure.snd]

/-- Conditional information vanishes precisely for conditional independence. -/
theorem measureCondMutualInfo_eq_zero_iff [CountableOrCountablyGenerated X (Y × Z)]
    [IsMarkovKernel κ] :
    measureCondMutualInfo μ κ = 0 ↔ ∀ᵐ x ∂μ, κ x = (κ x).fst.prod (κ x).snd := by
  have hm : Measurable fun x => measureMutualInfo (κ x) := by
    simpa only [Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply, measureMutualInfo,
      Measure.fst, Measure.snd] using measurable_klDiv_kernel κ (κ.fst ×ₖ κ.snd)
  rw [measureCondMutualInfo, lintegral_eq_zero_iff hm]
  simp only [Filter.EventuallyEq, Pi.zero_apply, measureMutualInfo_eq_zero_iff]

section Kernels

variable [hY : CountableOrCountablyGenerated X Y] [hZ : CountableOrCountablyGenerated X Z]
    [IsMarkovKernel κ]

local instance : CountableOrCountablyGenerated X (Y × Z) := by
  rcases hY with (h | h) <;> rcases hZ with (g | g) <;> infer_instance

/-- The divergence to a law with conditionally independent outputs splits into
conditional information and two discrepancies. The first compares the input and
first output jointly. The second compares second-output kernels at the true input. -/
theorem klDiv_compProd_prod_eq_measureCondMutualInfo_add
    [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (η : Kernel X Y) (θ : Kernel X Z) [IsMarkovKernel η] [IsMarkovKernel θ] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ (η ×ₖ θ)) = measureCondMutualInfo μ κ +
      (klDiv (μ ⊗ₘ κ.fst) (ν ⊗ₘ η) + klDiv (μ ⊗ₘ κ.snd) (μ ⊗ₘ θ)) := by
  have hm : Measurable fun x => klDiv (κ.fst x) (η x) + klDiv (κ.snd x) (θ x) :=
    (measurable_klDiv_kernel κ.fst η).add (measurable_klDiv_kernel κ.snd θ)
  rw [klDiv_compProd_eq_add_lintegral, klDiv_compProd_eq_add_lintegral,
    klDiv_compProd_right_eq_lintegral, measureCondMutualInfo, add_assoc (klDiv μ ν),
    ← lintegral_add_left (measurable_klDiv_kernel κ.fst η), add_left_comm _ (klDiv μ ν),
    ← lintegral_add_right _ hm]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Kernel.prod_apply, klDiv_prod_eq_measureMutualInfo_add]
  simp only [Kernel.fst_apply, Kernel.snd_apply, Measure.fst, Measure.snd]

variable [IsProbabilityMeasure μ]

/-- Equation (4.6). Among all Markov laws with the first coordinate as the
middle of the chain, the true input and conditionally independent outputs
with their true conditional marginals minimize divergence. -/
theorem isLeast_klDiv_compProd_prod :
    IsLeast {d | ∃ (ν : Measure X) (η : Kernel X Y) (θ : Kernel X Z),
      IsProbabilityMeasure ν ∧ IsMarkovKernel η ∧ IsMarkovKernel θ ∧
        d = klDiv (μ ⊗ₘ κ) (ν ⊗ₘ (η ×ₖ θ))} (measureCondMutualInfo μ κ) := by
  refine ⟨⟨μ, κ.fst, κ.snd, inferInstance, inferInstance, inferInstance,
    measureCondMutualInfo_eq_klDiv μ κ⟩, ?_⟩
  rintro _ ⟨ν, η, θ, hν, hη, hθ, rfl⟩
  rw [klDiv_compProd_prod_eq_measureCondMutualInfo_add]
  exact le_self_add

/-- Kolmogorov's identity for the information between a pair and a third
observation, conditioning on the first member of the pair. -/
theorem measureMutualInfo_chain :
    measureMutualInfo ((μ ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm) =
      measureMutualInfo (μ ⊗ₘ κ.snd) + measureCondMutualInfo μ κ := by
  let e : X × Y × Z ≃ᵐ (X × Y) × Z := MeasurableEquiv.prodAssoc.symm
  have hf : ((μ ⊗ₘ κ).map e).fst = μ ⊗ₘ κ.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable, Kernel.fst_eq,
      Measure.compProd_map measurable_fst]
    rfl
  have hs : ((μ ⊗ₘ κ).map e).snd = κ.snd ∘ₘ μ := by
    rw [← Measure.snd_compProd, Measure.snd, Measure.snd, Kernel.snd_eq,
      Measure.compProd_map measurable_snd, Measure.map_map measurable_snd e.measurable,
      Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd)]
    rfl
  have hη (ν : Measure Z) [IsProbabilityMeasure ν] :
      κ.fst ⊗ₖ Kernel.const (X × Y) ν = κ.fst ×ₖ Kernel.const X ν := by
    ext x s hs
    rw [Kernel.compProd_apply hs, Kernel.prod_apply, Measure.prod_apply hs]
    rfl
  change measureMutualInfo ((μ ⊗ₘ κ).map e) = _
  rw [measureMutualInfo, hf, hs, ← Measure.compProd_const, ← Measure.compProd_assoc,
    klDiv_map_measurableEmbedding e.measurableEmbedding, hη,
    klDiv_compProd_prod_eq_measureCondMutualInfo_add, klDiv_self, zero_add,
    Measure.compProd_const, measureMutualInfo, Measure.fst_compProd, Measure.snd_compProd,
    add_comm]

end Kernels

variable [StandardBorelSpace Z]

section Variables

variable [StandardBorelSpace Y]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X} {g : Ω → Y} {h : Ω → Z}

/-- For random variables, conditional information detects Mathlib's conditional
independence with respect to the σ-algebra generated by the conditioning variable. -/
theorem measureCondMutualInfo_eq_zero_iff_condIndepFun [StandardBorelSpace Ω]
    [Nonempty Y] [Nonempty Z]
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    measureCondMutualInfo (P.map f) (condDistrib (fun ω => (g ω, h ω)) f P) = 0 ↔
      g ⟂ᵢ[f, hf; P] h := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have ha := (hg.prodMk hh).aemeasurable (μ := P)
  rw [measureCondMutualInfo_eq_klDiv, klDiv_eq_zero_iff,
    compProd_map_condDistrib hf.aemeasurable ha,
    condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hg hh hf,
    ← Measure.compProd_eq_comp_prod]
  apply iff_of_eq
  congr 1
  apply Measure.compProd_congr
  filter_upwards [condDistrib_comp hf.aemeasurable ha measurable_fst,
    condDistrib_comp hf.aemeasurable ha measurable_snd] with x hx hy
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.fst_eq, Kernel.snd_eq, ← hx, ← hy]
  rfl

/-- Simple chain rule in terms of the original random variables. -/
theorem measureMutualInfo_chain_map [Nonempty Y] [Nonempty Z]
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    measureMutualInfo (P.map fun ω => ((f ω, g ω), h ω)) =
      measureMutualInfo (P.map fun ω => (f ω, h ω)) +
        measureCondMutualInfo (P.map f) (condDistrib (fun ω => (g ω, h ω)) f P) := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have ha := (hg.prodMk hh).aemeasurable (μ := P)
  have he := measureMutualInfo_chain (P.map f) (condDistrib (fun ω => (g ω, h ω)) f P)
  rw [Kernel.snd_eq, Measure.compProd_map measurable_snd,
    compProd_map_condDistrib hf.aemeasurable ha,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hf.prodMk (hg.prodMk hh)),
    Measure.map_map (measurable_id.prodMap measurable_snd) (hf.prodMk (hg.prodMk hh))] at he
  exact he

variable [StandardBorelSpace Ω] [StandardBorelSpace X]

/-- If the endpoints are conditionally independent given the middle observation,
replacing the middle by the first cannot increase information about the last.
Equality requires the reverse conditional independence or infinite retained information. -/
theorem measureMutualInfo_dataProcessing
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hind : f ⟂ᵢ[g, hg; P] h) :
    let a := measureMutualInfo (P.map fun ω => (f ω, h ω))
    let b := measureMutualInfo (P.map fun ω => (g ω, h ω))
    a ≤ b ∧ (a = b ↔ a = ⊤ ∨ g ⟂ᵢ[f, hf; P] h) := by
  intro a b
  have : Nonempty X := (nonempty_of_isProbabilityMeasure P).map f
  have : Nonempty Y := (nonempty_of_isProbabilityMeasure P).map g
  have : Nonempty Z := (nonempty_of_isProbabilityMeasure P).map h
  have he := measureMutualInfo_map (P.map fun ω => ((f ω, g ω), h ω))
    MeasurableEquiv.prodComm.measurableEmbedding MeasurableEmbedding.id
  rw [Measure.map_map (MeasurableEquiv.prodComm.measurable.prodMap measurable_id)
    ((hf.prodMk hg).prodMk hh)] at he
  change measureMutualInfo (P.map fun ω => ((g ω, f ω), h ω)) = _ at he
  rw [measureMutualInfo_chain_map hg hf hh, measureMutualInfo_chain_map hf hg hh,
    (measureCondMutualInfo_eq_zero_iff_condIndepFun hg hf hh).mpr hind, add_zero] at he
  change b = a + _ at he
  rw [he, ← measureCondMutualInfo_eq_zero_iff_condIndepFun hf hg hh]
  refine ⟨le_self_add, ?_⟩
  rw [eq_comm, ForMathlib.ENNReal.add_eq_self_iff]

/-- Information between the endpoints of a Markov chain of four variables is bounded
by information across its middle edge. Only the two indicated conditional
independences are needed. -/
theorem measureMutualInfo_le_middle {W : Type*} [MeasurableSpace W] [StandardBorelSpace W]
    {k : Ω → W} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hk : Measurable k)
    (h₁ : f ⟂ᵢ[g, hg; P] k)
    (h₂ : g ⟂ᵢ[h, hh; P] k) :
    measureMutualInfo (P.map fun ω => (f ω, k ω)) ≤
      measureMutualInfo (P.map fun ω => (g ω, h ω)) := by
  have ha := (measureMutualInfo_dataProcessing hf hg hk h₁).1
  have hb := (measureMutualInfo_dataProcessing hk hh hg h₂.symm).1
  rw [← measureMutualInfo_swap, ← measureMutualInfo_swap (P.map fun ω => (h ω, g ω)),
    Measure.map_map measurable_swap (hk.prodMk hg),
    Measure.map_map measurable_swap (hh.prodMk hg)] at hb
  exact ha.trans hb

end Variables

/-- Full information chain rule. Each term compares the next coordinate with the
observation, conditional on the preceding coordinates. The empty sum is zero. -/
theorem measureMutualInfo_eq_sum_conditional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty Z] {h : Ω → Z} (hh : Measurable h)
    {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [∀ i, Nonempty (α i)] (F : Ω → ∀ i, α i) (hF : Measurable F) :
    measureMutualInfo (P.map fun ω => (F ω, h ω)) =
      ∑ i : Fin n, measureCondMutualInfo (P.map (Fin.take i.val i.isLt.le ∘ F))
        (condDistrib (fun ω => (F ω i, h ω)) (Fin.take i.val i.isLt.le ∘ F) P) := by
  induction n with
  | zero =>
    have he : F = fun _ => fun i => i.elim0 := funext fun _ => funext fun i => i.elim0
    have : IsProbabilityMeasure (P.map fun ω => (F ω, h ω)) :=
      (Measure.isProbabilityMeasure_map_iff (hF.prodMk hh).aemeasurable).mpr inferInstance
    rw [Finset.univ_eq_empty, Finset.sum_empty, measureMutualInfo_eq_zero_iff,
      Measure.fst_map_prodMk hF hh, Measure.snd_map_prodMk hF hh]
    apply (indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hh.aemeasurable).mp
    rw [he]
    exact indepFun_const_left _ _
  | succ n ih =>
    let g := fun ω (i : Fin n) => F ω i.castSucc
    have hg : Measurable g := Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp hF
    have hm : Measurable fun ω => F ω (Fin.last n) := (measurable_pi_apply (Fin.last n)).comp hF
    have he := measureMutualInfo_map (P.map fun ω => (F ω, h ω))
      (ForMathlib.MeasurableEmbedding.splitLast α) MeasurableEmbedding.id
    rw [Measure.map_map ((ForMathlib.MeasurableEmbedding.splitLast α).measurable.prodMap
      measurable_id) (hF.prodMk hh)] at he
    rw [← he, Fin.sum_univ_castSucc]
    change measureMutualInfo (P.map fun ω => ((g ω, F ω (Fin.last n)), h ω)) = _
    rw [measureMutualInfo_chain_map hg hm hh, ih g hg]
    rfl

-- In Theorem 3.7(c) take X = Y = (U,V) and Z = U for independent standard Gaussians.
-- Both information values are infinite, yet V is not independent of itself given U.
private example :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P),
      Prod.fst ⟂ᵢ[id, measurable_id; P] id ∧
      measureMutualInfo (P.map fun w => (w.1, w)) =
        measureMutualInfo (P.map fun w => (w, w)) ∧
      ¬ id ⟂ᵢ[Prod.fst, measurable_fst; P] id := by
  let γ := gaussianReal 0 1
  let P := γ.prod γ
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hcopy (f : ℝ × ℝ → ℝ) (hf : Measurable f) (he : P.map f = γ) :
      measureMutualInfo (P.map fun w => (f w, w)) = ⊤ := by
    have ha : Measurable (fun w => (f w, w)) := hf.prodMk measurable_id
    have : IsProbabilityMeasure (P.map fun w => (f w, w)) :=
      (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
    have h := measureMutualInfo_map_le (P.map fun w => (f w, w)) measurable_id hf
    rw [Measure.map_map (measurable_id.prodMap hf) ha] at h
    have hd := (measureMutualInfo_diagonal γ fun s hs => by
      simp [prob_compl_eq_one_sub hs.measurableSet, hs.measure_zero]).2
    rw [← he, Measure.map_map (by fun_prop) hf] at hd
    exact top_unique (hd.symm.trans_le h)
  have hi := condIndepFun_self_right (μ := P) measurable_fst measurable_id
  refine ⟨P, inferInstance, hi, ?_, ?_⟩
  · have ht := hcopy Prod.fst measurable_fst Measure.fst_prod
    exact le_antisymm (measureMutualInfo_dataProcessing measurable_fst measurable_id
      measurable_id hi).1 (le_top.trans_eq ht.symm)
  intro hr
  have hz := (measureCondMutualInfo_eq_zero_iff_condIndepFun measurable_fst
    measurable_snd measurable_snd).mpr (hr.comp measurable_snd measurable_snd)
  have hc := measureMutualInfo_chain_map (P := P) measurable_fst measurable_snd measurable_snd
  have hs := measureMutualInfo_swap (P.map fun w => (w.2, w))
  rw [Measure.map_map measurable_swap
      (show Measurable (fun w : ℝ × ℝ => (w.2, w)) by fun_prop),
    hcopy Prod.snd measurable_snd Measure.snd_prod] at hs
  have hp : measureMutualInfo P = 0 := by
    rw [measureMutualInfo_eq_zero_iff, Measure.fst_prod, Measure.snd_prod]
  simp only [Prod.mk.eta, ← Function.id_def, Measure.map_id, hp, hz, add_zero] at hc
  exact ENNReal.zero_ne_top (hc.symm.trans hs)

end Cslib.Probability
