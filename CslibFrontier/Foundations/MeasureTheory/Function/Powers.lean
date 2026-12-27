/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Powers of real functions and their image measures

## Main results

* `ae_cpow_eq_exp_mul_log` relates complex powers to exponentials of the real logarithm.
* `ae_pos_of_power_sublevels` excludes a nonpositive part of positive mass.
* `map_rpow_restrict_sublevel` turns an exact power law into a constant density.
-/

public section

open MeasureTheory Set Filter
open scoped Topology
namespace Cslib.ForMathlib

/-- Express complex powers of an almost everywhere positive function through its real log. -/
theorem ae_cpow_eq_exp_mul_log {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {K : E → ℝ} (hp : ∀ᵐ x ∂μ, 0 < K x) (z : ℂ) :
    (fun x => (K x : ℂ) ^ z) =ᵐ[μ] fun x => Complex.exp (z * (Real.log (K x) : ℂ)) := by
  filter_upwards [hp] with x hx
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm]

/-- An exact positive power law near zero excludes nonpositive values almost everywhere. -/
theorem ae_pos_of_power_sublevels {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {K : E → ℝ} {l V : ℝ} (hl : 0 < l)
    (hs : ∀ᶠ ε : ℝ in 𝓝[>] 0, μ {x | K x ≤ ε} = ENNReal.ofReal (ε ^ l * V)) :
    ∀ᵐ x ∂μ, 0 < K x := by
  have ht := ENNReal.tendsto_ofReal
    (((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) tendsto_id).rpow_const_nhds_zero
      hl).mul_const V)
  rw [zero_mul, ENNReal.ofReal_zero] at ht
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto ht
  filter_upwards [hs, self_mem_nhdsWithin] with ε he (hp : 0 < ε)
  rw [id_eq, ← he]
  exact measure_mono fun x hx => (not_lt.mp hx).trans hp.le

/-- Raising the loss to its sublevel exponent gives constant density on a right interval. -/
theorem map_rpow_restrict_sublevel {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {K : E → ℝ} {l V δ : ℝ}
    (hl : 0 < l) (hδ : 0 < δ) (hm : AEMeasurable K μ)
    (hs : ∀ ε ∈ Set.Ioc 0 δ, μ {x | K x ≤ ε} = ENNReal.ofReal (ε ^ l * V)) :
    (μ.restrict {x | K x ≤ δ}).map (fun x => K x ^ l) =
      ENNReal.ofReal V • (volume.restrict (Set.Ioc 0 (δ ^ l))) := by
  have hp := ae_pos_of_power_sublevels μ hl ((nhdsGT_basis_Ioc 0).eventually_iff.mpr ⟨δ, hδ, hs⟩)
  have : IsFiniteMeasure (μ.restrict {x | K x ≤ δ}) := by
    apply isFiniteMeasure_restrict.mpr
    rw [hs δ ⟨hδ, le_rfl⟩]
    exact ENNReal.ofReal_ne_top
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply_of_aemeasurable (hm.restrict.pow_const l) measurableSet_Iic,
    Measure.restrict_apply₀' (nullMeasurableSet_le hm aemeasurable_const),
    _root_.smul_apply, Measure.restrict_apply measurableSet_Iic, inter_comm (Iic t),
    Ioc_inter_Iic, Real.volume_Ioc, sub_zero, smul_eq_mul]
  by_cases ht : 0 < t
  · let a := min (δ ^ l) t
    have ha : 0 < a := lt_min (Real.rpow_pos_of_pos hδ _) ht
    have he := hs (a ^ l⁻¹) ⟨Real.rpow_pos_of_pos ha _,
      (Real.rpow_inv_le_iff_of_pos ha.le hδ.le hl).mpr (min_le_left _ _)⟩
    rw [Real.rpow_inv_rpow ha.le hl.ne', ENNReal.ofReal_mul ha.le, mul_comm] at he
    refine Eq.trans (measure_congr ?_) he
    filter_upwards [hp] with x hx
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq,
      Real.le_rpow_inv_iff_of_pos hx.le ha.le hl, a, le_min_iff,
      Real.rpow_le_rpow_iff hx.le hδ.le hl, and_comm]
  · rw [ENNReal.ofReal_of_nonpos ((min_le_right _ _).trans (not_lt.mp ht)), mul_zero]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hp] with x hx
    exact fun h => ht ((Real.rpow_pos_of_pos hx l).trans_le h.1)

end Cslib.ForMathlib
