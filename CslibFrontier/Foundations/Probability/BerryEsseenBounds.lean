/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, Berry–Esseen inequalities)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import CslibFrontier.Foundations.Probability.BerryEsseen
import CslibFrontier.Foundations.Probability.CDF

/-!
# Strict, interval and unnormalized Berry–Esseen bounds

The cdf estimate for a normalized sum gives the strict inequality with the same error and
arbitrary interval probabilities with twice the error. Centering the summands and transforming
the Gaussian recovers the estimate for positive total variance.

We use extended third moments `‖X‖₃³`. The bounds still hold, vacuously, when a relevant
third absolute moment is infinite. In the finite case, third moments imply integrability.

## Main results

* `berryEsseen_sum_lt` compares probabilities of strict inequalities.
* `berryEsseen_sum_mem` compares probabilities of arbitrary intervals.
* `berryEsseen_sum_variance` treats arbitrary means and positive total variance.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercises 5.16 and 5.17, p. 136][ODonnell2014]
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Cslib.ForMathlib.Probability

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ι → Ω → ℝ}

private theorem ofReal_le_sum_cube {d c : ℝ} (hc : 0 < c)
    (h : (∀ i, MemLp (X i) 3 P) → d ≤ c * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P) :
    ENNReal.ofReal d ≤ ENNReal.ofReal c * ∑ i, eLpNorm (X i) 3 P ^ 3 := by
  by_cases hfin : ∀ i, MemLp (X i) 3 P
  · refine (ENNReal.ofReal_le_ofReal (h hfin)).trans_eq ?_
    rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_sum_of_nonneg
      (fun i _ => integral_nonneg fun _ => by positivity)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Integrable (fun ω => |X i ω| ^ 3) P := by
      simpa only [Real.norm_eq_abs] using (hfin i).integrable_norm_pow (by norm_num)
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => by
      dsimp
      positivity)]
    have he := eLpNorm_nnreal_pow_eq_lintegral (p := (3 : ℝ≥0)) (by norm_num)
      (hfin i).aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at he
    simpa only [ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs] using he.symm
  obtain ⟨i, hi⟩ := not_forall.mp hfin
  have ht : eLpNorm (X i) 3 P = ∞ := by
    exact not_lt_top_iff.mp (mt memLp_iff_eLpNorm_of_isFiniteMeasure.mpr hi)
  rw [ENNReal.sum_eq_top.mpr ⟨i, Finset.mem_univ i, by simp [ht]⟩,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  exact le_top

private theorem berryEsseen_sum_event (hind : iIndepFun X P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    {s : Set ℝ} (hs : MeasurableSet s) {k : ℝ} (hk : 0 < k)
    (hcmp : ∀ {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {δ : ℝ},
      (∀ z, |cdf μ z - cdf ν z| ≤ δ) → |μ.real s - ν.real s| ≤ k * δ) :
    ENNReal.ofReal |P.real {ω | ∑ i, X i ω ∈ s} - (gaussianReal 0 1).real s| ≤
      ENNReal.ofReal (k * 30) * ∑ i, eLpNorm (X i) 3 P ^ 3 := by
  refine ofReal_le_sum_cube (X := X) (P := P) (by positivity) fun hL3 => ?_
  have hm : AEMeasurable (fun ω => ∑ i, X i ω) P :=
    (memLp_finsetSum Finset.univ fun i _ => hL3 i).aemeasurable
  have := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  change |P.real ((fun ω => ∑ i, X i ω) ⁻¹' s) - _| ≤ _
  rw [← map_measureReal_apply_of_aemeasurable hm hs, mul_assoc]
  apply hcmp
  intro z
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hm measurableSet_Iic]
  exact berryEsseen_sum hind hL3 hmean hvar z

/-- **Strict Berry–Esseen bound** [O'Donnell, Exercise 5.16(a)][ODonnell2014].
The open half-line has the same constant as the closed half-line. -/
theorem berryEsseen_sum_lt (hind : iIndepFun X P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1) (z : ℝ) :
    ENNReal.ofReal |P.real {ω | ∑ i, X i ω < z} - (gaussianReal 0 1).real (Iio z)| ≤
      30 * ∑ i, eLpNorm (X i) 3 P ^ 3 := by
  have hb := berryEsseen_sum_event hind hmean hvar (measurableSet_Iio (a := z))
    (k := 1) one_pos (fun h => by
      rw [one_mul]
      exact Cslib.ForMathlib.ProbabilityTheory.abs_measureReal_sub_le_of_isLowerSet h
        (IsLowerSet.Iio z))
  norm_num [mem_Iio] at hb
  exact hb

/-- **Interval Berry–Esseen bound** [O'Donnell, Exercise 5.16(b)][ODonnell2014].
The interval may be open, closed, half-open, unbounded, a singleton or empty. -/
theorem berryEsseen_sum_mem (hind : iIndepFun X P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    {s : Set ℝ} (hs : OrdConnected s) :
    ENNReal.ofReal |P.real {ω | ∑ i, X i ω ∈ s} - (gaussianReal 0 1).real s| ≤
      60 * ∑ i, eLpNorm (X i) 3 P ^ 3 := by
  have hb := berryEsseen_sum_event hind hmean hvar hs.measurableSet
    (k := 2) two_pos (fun h =>
      Cslib.ForMathlib.ProbabilityTheory.abs_measureReal_sub_le_of_ordConnected h hs)
  norm_num at hb
  exact hb

private theorem cdf_gaussianReal_standardize (m v u : ℝ) (hv : 0 < v) :
    cdf (gaussianReal m v.toNNReal) u = cdf (gaussianReal 0 1) ((u - m) / √v) := by
  have hmap : gaussianReal m v.toNNReal =
      (gaussianReal 0 1).map (fun x => √v * x + m) := by
    rw [show (fun x => √v * x + m) = (· + m) ∘ (√v * ·) from rfl,
      ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
      gaussianReal_map_const_mul, mul_zero, mul_one, gaussianReal_map_add_const, zero_add]
    congr 1
    exact NNReal.eq (by simp [Real.sq_sqrt hv.le, Real.toNNReal_of_nonneg hv.le])
  rw [cdf_eq_real, cdf_eq_real, hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic, le_div_iff₀ (Real.sqrt_pos.mpr hv), le_sub_iff_add_le,
    mul_comm x]

/-- **Unnormalized Berry–Esseen bound** [O'Donnell, Exercise 5.17][ODonnell2014].
For independent summands with positive total variance `V`, compare with
the Gaussian with matching mean and variance. The numerator uses centered third moments. -/
theorem berryEsseen_sum_variance (hind : iIndepFun X P)
    (hv : 0 < ∑ i, Var[X i; P]) (u : ℝ) :
    let m := ∑ i, ∫ ω, X i ω ∂P
    let V := ∑ i, Var[X i; P]
    ENNReal.ofReal |P.real {ω | ∑ i, X i ω ≤ u} - cdf (gaussianReal m V.toNNReal) u| ≤
      ENNReal.ofReal (30 / V ^ (3 / 2 : ℝ)) *
        ∑ i, eLpNorm (fun ω => X i ω - ∫ x, X i x ∂P) 3 P ^ 3 := by
  intro m V
  let Y := fun i ω => X i ω - ∫ x, X i x ∂P
  have hV : 0 < V := hv
  refine ofReal_le_sum_cube (X := Y) (P := P) (by positivity) fun hL3 => ?_
  have hX (i) : MemLp (X i) 3 P := by
    simpa [Y, Pi.add_def] using (hL3 i).add (memLp_const (∫ x, X i x ∂P))
  have hi : iIndepFun Y P :=
    hind.comp (fun i t => t - ∫ x, X i x ∂P) (fun _ => measurable_sub_const _)
  have hm (i) : ∫ ω, Y i ω ∂P = 0 := by
    rw [show Y i = (fun ω => X i ω - ∫ x, X i x ∂P) from rfl,
      integral_sub ((hX i).integrable (by norm_num)) (integrable_const _)]
    simp
  have he : (∑ i, ∫ ω, Y i ω ^ 2 ∂P) = V :=
    Finset.sum_congr rfl fun i _ => (variance_eq_integral (hX i).aemeasurable).symm
  have hb := berryEsseen_sum_of_pos hi hL3 hm (he.symm ▸ hV) ((u - m) / √V)
  rw [he, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hV).ne'] at hb
  have hevent : {ω | ∑ i, Y i ω ≤ u - m} = {ω | ∑ i, X i ω ≤ u} := by
    ext ω
    simp only [mem_ofPred_eq, Y, Finset.sum_sub_distrib, m, sub_le_sub_iff_right]
  rw [hevent, ← cdf_gaussianReal_standardize m V u hV] at hb
  exact hb.trans_eq (by ring)

end Cslib.ForMathlib.Probability
