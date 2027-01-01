/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.DifferentialEntropy
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.MeasureTheory.SetAlgebra

/-!
# Differential entropy with infinite and undefined values

The reference measure is explicit. For random vectors take Lebesgue measure.
For conditional entropy take its product with the law of the conditioning variable.
The Radon–Nikodym derivative of the joint law against this product is the conditional
density. The finite case agrees with the density integral used in Fourier analysis.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Definition 2.6, p. 27.
-/

public section

namespace Cslib.Probability

open MeasureTheory Cslib.ForMathlib.Analysis
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- For a probability law and a σ-finite reference, differential entropy in nats.
Without absolute continuity the value is `some ⊥`. If both entropy parts are
infinite it is `none`. For general measures the same formula integrates the
positive and negative parts of `-f log f` for `f = (P.rnDeriv μ).toReal` in the
absolutely continuous case. It does not normalize the mass or assert that this
function is a density outside the Radon–Nikodym hypotheses. -/
noncomputable def extendedDiffEntropy (P μ : Measure α) : Option EReal :=
  open Classical in
  if P ≪ μ then
    let f := fun x => Real.negMulLog (P.rnDeriv μ x).toReal
    let a := ∫⁻ x, ENNReal.ofReal (f x) ∂μ
    let b := ∫⁻ x, ENNReal.ofReal (-f x) ∂μ
    if a = ⊤ ∧ b = ⊤ then none else some ((a : EReal) - b)
  else some ⊥

/-- Differential entropy of the first coordinate given the second. The reference
measure `μ` applies to the first coordinate only. -/
@[expose] noncomputable def conditionalDiffEntropy (P : Measure (α × β))
    (μ : Measure α) : Option EReal :=
  extendedDiffEntropy P (μ.prod P.snd)

/-- A law singular in whole or in part has entropy negative infinity. -/
theorem extendedDiffEntropy_of_not_ac {P μ : Measure α} (h : ¬ P ≪ μ) :
    extendedDiffEntropy P μ = some ⊥ := by
  simp [extendedDiffEntropy, h]

/-- Differential entropy of a density as the integral of negative log density under
its law. The real integrals have the Bochner default outside the integrable case. -/
theorem diffEntropy_eq_neg_log {P μ : Measure α} [SigmaFinite P] [SigmaFinite μ]
    (h : P ≪ μ) :
    diffEntropy μ (fun x => (P.rnDeriv μ x).toReal) =
      ∫ x, -Real.log (P.rnDeriv μ x).toReal ∂P := by
  rw [diffEntropy, ← integral_toReal_rnDeriv_mul h]
  simp only [Real.negMulLog_def, neg_mul, mul_neg]

/-- For an integrable entropy density the extended value is the usual real integral. -/
theorem extendedDiffEntropy_eq_diffEntropy {P μ : Measure α}
    (hp : P ≪ μ) (hi : Integrable (fun x => Real.negMulLog (P.rnDeriv μ x).toReal) μ) :
    extendedDiffEntropy P μ = some (diffEntropy μ (fun x => (P.rnDeriv μ x).toReal) : EReal) := by
  have h₁ := ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.2).ne
  have h₂ := ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.neg.2).ne
  simp only [Pi.neg_apply] at h₂
  simp only [extendedDiffEntropy, hp, ↓reduceIte, h₁, false_and, diffEntropy,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, EReal.coe_sub,
    EReal.coe_ennreal_toReal h₁, EReal.coe_ennreal_toReal h₂]

/-- For a σ-finite measure with density, entropy integrates negative log density, including
the possibility that both parts diverge. This applies to the conditional density by
taking the reference to be the product with the second marginal. -/
theorem extendedDiffEntropy_eq_expectation {P μ : Measure α} [SigmaFinite P]
    [SigmaFinite μ] (hp : P ≪ μ) :
    extendedDiffEntropy P μ =
      let a := ∫⁻ x, ENNReal.ofReal (-Real.log (P.rnDeriv μ x).toReal) ∂P
      let b := ∫⁻ x, ENNReal.ofReal (Real.log (P.rnDeriv μ x).toReal) ∂P
      if a = ⊤ ∧ b = ⊤ then none else some ((a : EReal) - b) := by
  have aux (g : ℝ → ℝ) (hg : Measurable g) :
      ∫⁻ x, ENNReal.ofReal (g (P.rnDeriv μ x).toReal) ∂P =
        ∫⁻ x, ENNReal.ofReal ((P.rnDeriv μ x).toReal * g (P.rnDeriv μ x).toReal) ∂μ := by
    rw [← lintegral_rnDeriv_mul hp (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_ne_top P μ] with x hx
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  simp only [extendedDiffEntropy, hp, ↓reduceIte, aux (fun t => -Real.log t) (by fun_prop),
    aux Real.log (by fun_prop), Real.negMulLog_def, neg_mul, mul_neg, neg_neg]

open MeasurableSpace in
/-- For a finite joint measure with a density relative to the reference times its second marginal,
the density used in conditional differential entropy gives the conditional law of the
first coordinate for almost every observation. -/
theorem condKernel_swap_eq_withDensity [StandardBorelSpace α] [Nonempty α]
    {P : Measure (α × β)} [IsFiniteMeasure P] {μ : Measure α} [SigmaFinite μ]
    (hp : P ≪ μ.prod P.snd) :
    ∀ᵐ y ∂P.snd, (P.map Prod.swap).condKernel y =
      μ.withDensity fun x => P.rnDeriv (μ.prod P.snd) (x, y) := by
  let f := P.rnDeriv (μ.prod P.snd)
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  let A := generateSetAlgebra (countableGeneratingSet α)
  have hA : ‹MeasurableSpace α› = generateFrom A := by
    unfold A
    rw [generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]
  have hC : A.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have h (s : Set α) (hs : s ∈ A) : ∀ᵐ y ∂P.snd, (P.map Prod.swap).condKernel y s =
      (μ.withDensity fun x => f (x, y)) s := by
    have hsm : MeasurableSet s := hA.symm ▸ measurableSet_generateFrom hs
    simp only [withDensity_apply _ hsm]
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((P.map Prod.swap).condKernel.measurable_coe hsm) hf.lintegral_prod_left' ?_
    intro t ht _
    have he := (P.map Prod.swap).setLIntegral_condKernel_eq_measure_prod ht hsm
    rw [Measure.fst_map_swap, Measure.map_apply measurable_swap (ht.prod hsm)] at he
    rw [he, ← setLIntegral_prod_symm f hf.aemeasurable, Measure.setLIntegral_rnDeriv hp]
    congr 1
    ext
    exact and_comm
  have ha : IsSetAlgebra A := isSetAlgebra_generateSetAlgebra
  filter_upwards [ae_ball_iff hC |>.mpr h] with y hy
  exact ext_of_generate_finite A hA (fun _ hs _ ht _ => ha.inter_mem hs ht)
    hy (hy _ ha.univ_mem)

/-- Independent side information preserves differential entropy, even when it is
infinite or undefined. -/
theorem conditionalDiffEntropy_prod (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (μ : Measure α) [SigmaFinite μ] :
    conditionalDiffEntropy (P.prod Q) μ = extendedDiffEntropy P μ := by
  simp only [conditionalDiffEntropy, Measure.snd_prod]
  by_cases h : P ≪ μ
  · have hac := h.prod (Measure.AbsolutelyContinuous.rfl (μ := Q))
    have he : (P.prod Q).rnDeriv (μ.prod Q) =ᵐ[μ.prod Q] fun z => P.rnDeriv μ z.1 := by
      have hd : P.prod Q = (μ.prod Q).withDensity (fun z => P.rnDeriv μ z.1) := by
        rw [← prod_withDensity_left (Measure.measurable_rnDeriv _ _),
          Measure.withDensity_rnDeriv_eq _ _ h]
      rw [hd]
      exact Measure.rnDeriv_withDensity _ (by fun_prop)
    have aux (g : ℝ≥0∞ → ℝ≥0∞) (hg : Measurable g) :
        ∫⁻ z, g ((P.prod Q).rnDeriv (μ.prod Q) z) ∂μ.prod Q =
          ∫⁻ x, g (P.rnDeriv μ x) ∂μ := by
      rw [lintegral_congr_ae (he.mono fun _ hz => congrArg g hz),
        lintegral_prod _ (by fun_prop)]
      simp
    simp only [extendedDiffEntropy, h, hac, ↓reduceIte]
    rw [aux (fun t => ENNReal.ofReal (Real.negMulLog t.toReal)) (by fun_prop),
      aux (fun t => ENNReal.ofReal (-Real.negMulLog t.toReal)) (by fun_prop)]
  · have hn : ¬ P.prod Q ≪ μ.prod Q := by
      intro ha
      apply h
      intro s hs
      simpa using ha (s := s ×ˢ Set.univ) (by simp [hs])
    rw [extendedDiffEntropy_of_not_ac hn, extendedDiffEntropy_of_not_ac h]

end Cslib.Probability
