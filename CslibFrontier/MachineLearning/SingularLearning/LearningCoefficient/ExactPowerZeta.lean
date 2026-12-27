/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import CslibFrontier.Foundations.MeasureTheory.Function.Powers
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Continuation from exact power sublevels

## Main results

`zeta_of_exact_power_sublevels` computes the principal part of the complex moment integral.
Raising the loss to the sublevel exponent gives constant density without differentiating the
distribution function. On the complement of the sublevel the log loss is essentially bounded,
so its complex moment generating function is entire.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open Cslib.ForMathlib ProbabilityTheory

namespace Cslib.MachineLearning

/-- An exact power law gives the sharp integrability half-plane and an entire remainder. -/
theorem zeta_of_exact_power_sublevels {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {K : E → ℝ} {l V : ℝ}
    (hl : 0 < l) (hV : 0 < V) (hm : AEMeasurable K μ)
    (hb : ∃ M : ℝ, ∀ᵐ x ∂μ, K x ≤ M)
    (hs : ∀ᶠ ε : ℝ in 𝓝[>] 0, μ {x | K x ≤ ε} = ENNReal.ofReal (ε ^ l * V)) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z : ℂ,
      (Integrable (fun x => (K x : ℂ) ^ z) μ ↔ -l < z.re) ∧
      (-l < z.re → (∫ x, (K x : ℂ) ^ z ∂μ) =
        G z + ((l * V : ℝ) : ℂ) / (z + (l : ℂ))) := by
  obtain ⟨δ, hδ, hδs⟩ := (nhdsGT_basis_Ioc 0).eventually_iff.mp hs
  let s := {x | K x ≤ δ}
  have hS : NullMeasurableSet s μ := nullMeasurableSet_le hm aemeasurable_const
  let ν := μ.restrict sᶜ
  obtain ⟨B, hB⟩ := hb
  have h : ∀ᵐ x ∂ν, K x ∈ Icc δ B :=
    ((ae_restrict_mem₀ hS.compl).and (ae_restrict_of_ae hB)).mono fun _ hx =>
      ⟨(not_le.mp hx.1).le, hx.2⟩
  have hk : AEMeasurable K ν := hm.restrict
  let X := Real.log ∘ K
  have ha (z : ℂ) : z.re ∈ interior (ProbabilityTheory.integrableExpSet X ν) := by
    refine mem_interior_iff_mem_nhds.mpr (Eventually.of_forall fun t => ?_)
    apply integrable_exp_mul_of_mem_Icc (a := Real.log δ) (b := Real.log B) hk.log
    exact h.mono fun _ hx =>
      ⟨Real.log_le_log hδ hx.1, Real.log_le_log (hδ.trans_le hx.1) hx.2⟩
  have he := ae_cpow_eq_exp_mul_log (K := K) (h.mono fun _ hx => hδ.trans_le hx.1)
  let A := fun w : ℂ => ((l * V : ℝ) : ℂ) * (δ : ℂ) ^ (w + l)
  have hA (w : ℂ) : AnalyticAt ℂ A w := by
    have d : Differentiable ℂ (fun z : ℂ => z + l) := by fun_prop
    exact analyticAt_const.mul ((d.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hδ.ne'))).analyticAt w)
  refine ⟨fun z => dslope A (-l) z + complexMGF X ν z, fun z =>
    ((hA z).dslope _).differentiableAt.add (analyticAt_complexMGF (ha z)).differentiableAt, ?_⟩
  intro z
  have hi : IntegrableOn (fun x => (K x : ℂ) ^ z) sᶜ μ :=
    (integrable_cexp_mul_of_re_mem_interior_integrableExpSet (ha z)).congr (he z).symm
  let g := fun t : ℝ => (t : ℂ) ^ (z / l)
  have hg : Measurable g := by fun_prop
  have hf : AEMeasurable (fun x => K x ^ l) (μ.restrict s) := hm.restrict.pow_const l
  have hp := ae_pos_of_power_sublevels μ hl hs
  have hL := Complex.ofReal_ne_zero.mpr hl.ne'
  have eq : (fun x => (K x : ℂ) ^ z) =ᵐ[μ.restrict s] g ∘ (fun x => K x ^ l) := by
    filter_upwards [ae_restrict_of_ae hp] with x hx
    simp only [Function.comp_apply, g, ← Complex.cpow_mul_ofReal_nonneg hx.le,
      mul_div_cancel₀ _ hL]
  have hmap := map_rpow_restrict_sublevel μ hl hδ hm hδs
  have hd := Real.rpow_pos_of_pos hδ l
  have hz : -1 < (z / (l : ℂ)).re ↔ -l < z.re := by
    simp [Complex.div_ofReal_re, lt_div_iff₀ hl]
  have iff : Integrable (fun x => (K x : ℂ) ^ z) μ ↔ -l < z.re := by
    have hsplit := integrableOn_union (s := s) (t := sᶜ) (μ := μ)
      (f := fun x => (K x : ℂ) ^ z)
    rw [union_compl_self, integrableOn_univ, and_iff_left hi] at hsplit
    refine hsplit.trans ((integrable_congr eq).trans ?_)
    rw [← integrable_map_measure hg.aestronglyMeasurable hf, hmap,
      integrable_smul_measure (ENNReal.ofReal_pos.mpr hV).ne' ENNReal.ofReal_ne_top]
    exact ((integrableOn_Ioc_iff_integrableOn_Ioo (f := g) (μ := volume)
      (a := 0) (b := δ ^ l)).trans
      (intervalIntegral.integrableOn_Ioo_cpow_iff hd)).trans hz
  refine ⟨iff, fun hz' => ?_⟩
  have hne : z ≠ -(l : ℂ) := by
    rintro rfl
    simp at hz'
  have hn : z / (l : ℂ) + 1 ≠ 0 := by
    apply Complex.ne_zero_of_re_pos
    rw [Complex.add_re, Complex.one_re]
    exact neg_lt_iff_pos_add.mp (hz.mpr hz')
  dsimp only
  have htail : (∫ x in sᶜ, (K x : ℂ) ^ z ∂μ) = complexMGF X ν z :=
    integral_congr_ae (he z)
  rw [← integral_add_compl₀ hS (iff.mpr hz'), htail, integral_congr_ae eq]
  simp only [Function.comp_apply]
  rw [← integral_map hf hg.aestronglyMeasurable, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal hV.le, Complex.real_smul,
    dslope_of_ne _ hne, slope_def_field, sub_neg_eq_add]
  unfold g A
  rw [← intervalIntegral.integral_of_le hd.le, integral_cpow (.inl (hz.mpr hz')),
    Complex.ofReal_zero, Complex.zero_cpow hn, sub_zero,
    ← Complex.cpow_mul_ofReal_nonneg hδ.le, mul_add, mul_div_cancel₀ _ hL, mul_one,
    neg_add_cancel, Complex.cpow_zero, mul_one, Complex.ofReal_mul]
  have hzl : z + (l : ℂ) ≠ 0 := by simpa using sub_ne_zero.mpr hne
  field_simp
  ring

end Cslib.MachineLearning
