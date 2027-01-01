/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Conditional
public import CslibFrontier.Probability.Entropy.Kernel
import CslibFrontier.Probability.MutualInformation.Entropy

/-!
# The entropy chain rule from information

When the conditioning variable and the second observation together determine
the first, conditional information is the entire remaining entropy of the
first observation. Taking the whole tuple as the second observation gives
the entropy chain rule, even at infinite entropy.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 53, Remark 3.3.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Exact recovery given side information. The right side is in bits converted to nats. -/
theorem measureCondMutualInfo_eq_kernelConditionalEntropy [Countable Y]
    [MeasurableSingletonClass Y] [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {f : Ω → X} {g : Ω → Y} {h : Ω → Z} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {d : X × Z → Y} (hd : Measurable d)
    (he : ∀ᵐ ω ∂P, g ω = d (f ω, h ω)) :
    measureCondMutualInfo (P.map f) (condDistrib (fun ω => (g ω, h ω)) f P) =
      kernelConditionalEntropy (P.map f) (condDistrib g f P) * ENNReal.ofReal (Real.log 2) := by
  let κ := condDistrib (fun ω => (g ω, h ω)) f P
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have ha := (hg.prodMk hh).aemeasurable (μ := P)
  have hr : ∀ᵐ x ∂P.map f, ∀ᵐ z ∂κ x, z.1 = d (x, z.2) := by
    have hm : MeasurableSet {z : X × Y × Z | Prod.fst z.2 = d (z.1, Prod.snd z.2)} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    rw [← Measure.ae_compProd_iff hm, compProd_map_condDistrib hf.aemeasurable ha,
      ae_map_iff (hf.prodMk (hg.prodMk hh)).aemeasurable hm]
    exact he
  rw [measureCondMutualInfo, kernelConditionalEntropy,
    ← lintegral_mul_const _ (measurable_extendedEntropy_kernel _)]
  apply lintegral_congr_ae
  filter_upwards [hr, condDistrib_comp hf.aemeasurable ha measurable_fst] with x hx hy
  have hs : ((κ x).map Prod.swap).snd = condDistrib g f P x := by
    rw [Measure.snd_map_swap, Measure.fst]
    exact (hy.trans (Kernel.map_apply _ measurable_fst _)).symm
  have hi := (measureMutualInfo_le_entropy ((κ x).map Prod.swap)).2.mpr
    (Or.inr ⟨fun z => d (x, z), by fun_prop, (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_eq_fun measurable_snd (by fun_prop))).mpr hx⟩)
  simp only [measureMutualInfo_swap, hs] at hi
  exact hi

/-- The entropy of a discrete tuple in bits is the sum of the entropies of
its coordinates given their preceding prefixes, including the empty tuple. -/
theorem extendedEntropy_eq_sum_kernelConditionalEntropy
    {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, Countable (α i)] [∀ i, Nonempty (α i)]
    (F : Ω → ∀ i, α i) (hF : Measurable F) :
    letI := (Measure.isProbabilityMeasure_map_iff (μ := P) hF.aemeasurable).mpr inferInstance
    PMF.extendedEntropy (P.map F).toPMF =
      ∑ i : Fin n, kernelConditionalEntropy (P.map (Fin.take i.val i.isLt.le ∘ F))
        (condDistrib (fun ω => F ω i) (Fin.take i.val i.isLt.le ∘ F) P) := by
  have : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have he := measureMutualInfo_eq_sum_conditional (P := P) hF F hF
  have hd : (P.map F).map Function.diag = P.map (fun ω => (F ω, F ω)) := by
    rw [Measure.map_map (by fun_prop) hF]
    rfl
  rw [← hd, measureMutualInfo_diag] at he
  apply (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [he, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact measureCondMutualInfo_eq_kernelConditionalEntropy
    ((Measurable.of_eval fun _ => measurable_pi_apply _).comp hF)
    ((measurable_pi_apply i).comp hF) hF (d := fun z => z.2 i)
    ((measurable_pi_apply i).comp measurable_snd) (Filter.Eventually.of_forall fun _ => rfl)

end Cslib.Probability
