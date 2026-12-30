/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.MellinExpansion
public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.PowerChart
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.LinearCombination

/-!
# The zeta integral in one real power chart

## Main results

* `IsAbsPowerChart.integrableOn_iff` determines the exact half-plane of convergence
  on every sufficiently small ball.
* `IsAbsPowerChart.continuation` continues the integral to the complex plane.
  At the candidate `-(k+1)/n`, the residue is the degree `k+1` Taylor coefficient of
  the width multiplied by `(k+1)/n`.

The chart gives an increasing change of variable. Its derivative supplies the density
in the Mellin integral, and reflection recovers the derivative of the width.

The first pole at `-1/n` is simple. Apply `HasSimpleExpansion.pole_iff` at index zero.
Writing `V(t) = v(t) - v(-t)` for the width, the residue is `V'(0) / n = 2 * deriv v 0 / n`.
This is nonzero by the positive slope of the inverse coordinate and the positivity of `n`.
-/

public section

open MeasureTheory Metric Set Filter Cslib.ForMathlib.MellinExpansion
open scoped Topology ENNReal
namespace Cslib.MachineLearning

variable {a b r w : ℝ} {K v : ℝ → ℝ} {n : ℕ}

private theorem transport
    (ha : 0 < a) (hb : 0 < b) (hl : v (-a) = w - r) (hu : v b = w + r)
    (he : ∀ t ∈ Icc (-a) b, AnalyticAt ℝ v t ∧ 0 < deriv v t ∧ |K (v t)| = |t| ^ n)
    (z : ℂ) :
    (IntegrableOn (fun x => (↑|K x| : ℂ) ^ z) (ball w r) ↔ -1 < (n : ℝ) * z.re) ∧
    (∫ x in ball w r, (↑|K x| : ℂ) ^ z) =
      ∫ t in Ioo (-a) b, (↑|t| : ℂ) ^ ((n : ℂ) * z) * (↑(deriv v t) : ℂ) := by
  have hc' : ContinuousOn (deriv v) (Icc (-a) b) :=
    fun t ht => (he t ht).1.deriv.continuousAt.continuousWithinAt
  have hab := (neg_nonpos.mpr ha.le).trans hb.le
  let f := fun x => (↑|K x| : ℂ) ^ z
  let y := (n : ℂ) * z
  have hc : ContinuousOn v (Icc (-a) b) :=
    fun t ht => (he t ht).1.continuousAt.continuousWithinAt
  have hd : ∀ t ∈ Ioo (-a) b, HasDerivAt v (deriv v t) t :=
    fun t ht => (he t (Ioo_subset_Icc_self ht)).1.differentiableAt.hasDerivAt
  have hp : ∀ t ∈ Ioo (-a) b, 0 ≤ deriv v t :=
    fun t ht => (he t (Ioo_subset_Icc_self ht)).2.1.le
  have eq : EqOn (fun t => deriv v t • f (v t))
      (fun t => deriv v t • (↑|t| : ℂ) ^ y) (Icc (-a) b) := by
    intro t ht
    dsimp only [f, y]
    rw [(he t ht).2.2, ← Complex.ofReal_natCast, Complex.cpow_mul_ofReal_nonneg (abs_nonneg _),
      Real.rpow_natCast]
  have hi := integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg (g := f) hc hd hp hab
  have ht := integral_Icc_deriv_smul_of_deriv_nonneg (g := f) hc hd hp hab
  rw [hl, hu, integrableOn_congr_fun eq measurableSet_Icc] at hi
  rw [hl, hu, setIntegral_congr_fun measurableSet_Icc eq] at ht
  change (IntegrableOn f (ball w r) ↔ _) ∧ ((∫ x in ball w r, f x) = _)
  rw [Real.ball_eq_Ioo, ← integrableOn_Icc_iff_integrableOn_Ioo, ← hi,
    ← integral_Icc_eq_integral_Ioo, ← ht]
  have hh : y.re = (n : ℝ) * z.re := by simp [y]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hs
    rw [← hh, ← intervalIntegral.integrableOn_Ioo_cpow_iff hb,
      ← integrableOn_Icc_iff_integrableOn_Ioo]
    have hm := hs.continuousOn_smul (hc'.inv₀
      (fun t ht => (he t ht).2.1.ne')) isCompact_Icc
    apply (hm.mono_set (Icc_subset_Icc (neg_nonpos.mpr ha.le) le_rfl)).congr_fun _ measurableSet_Icc
    intro t ht'
    dsimp only
    rw [Pi.inv_apply, inv_smul_smul₀ (he t ⟨(neg_nonpos.mpr ha.le).trans ht'.1, ht'.2⟩).2.1.ne',
      abs_of_nonneg ht'.1]
  · intro hz
    apply IntegrableOn.continuousOn_smul _ hc' isCompact_Icc
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have h (c : ℝ) (hc : 0 < c) :
        IntervalIntegrable (fun t : ℝ => (↑|t| : ℂ) ^ y) volume 0 c := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le]
      exact ((intervalIntegral.integrableOn_Ioo_cpow_iff hc).mpr
        (show -1 < y.re by rwa [hh])).congr_fun
          (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioo
    refine IntervalIntegrable.trans ?_ (h b hb)
    simpa using ((h a ha).comp_sub_left 0).symm
  · rw [integral_Icc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by
      simp only [Complex.real_smul, y, mul_comm]

/-- Convergence on each sufficiently small ball holds exactly on the open half-plane. -/
theorem IsAbsPowerChart.integrableOn_iff (H : IsAbsPowerChart K w n v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z : ℂ,
      IntegrableOn (fun x => (↑|K x| : ℂ) ^ z) (ball w r) ↔ -1 < (n : ℝ) * z.re := by
  filter_upwards [H.intervals] with r ⟨a,b,ha,hb,hl,hu,he⟩
  exact fun z => (transport ha hb hl hu he z).1

/-- The Taylor coefficients of the sublevel width determine every residue
of the meromorphic continuation of the absolute loss integral. -/
theorem IsAbsPowerChart.continuation (H : IsAbsPowerChart K w n v)
    {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt (fun t => v t - v (-t)) p 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ F : ℂ → ℂ,
      HasSimpleExpansion F n (fun k => ((k : ℂ) + 1) * (p.coeff (k+1) : ℂ) / n) ∧
      ∀ z : ℂ, -1 < (n : ℝ) * z.re → F z = ∫ x in ball w r, (↑|K x| : ℂ) ^ z := by
  obtain ⟨q,hq⟩ := H.analytic.deriv
  have coeff {f : ℝ → ℝ} {s : FormalMultilinearSeries ℝ ℝ ℝ}
      (hf : HasFPowerSeriesAt f s 0) (k : ℕ) :
      iteratedDeriv k f 0 = k.factorial * s.coeff k := by
    obtain ⟨_, hr⟩ := hf
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hr.factorial_smul, nsmul_eq_mul]
    rfl
  have hn : AnalyticAt ℝ (fun x => v (-x)) 0 := by
    have h : AnalyticAt ℝ v (-0) := by rw [neg_zero]; exact H.analytic
    exact h.comp (f := fun x => -x) analyticAt_id.neg
  have profile (k : ℕ) : (k + 1 : ℝ) * p.coeff (k+1) = (1 + (-1 : ℝ) ^ k) * q.coeff k := by
    have he := coeff hp (k+1)
    change iteratedDeriv (k+1) (v - fun x => v (-x)) 0 = _ at he
    rw [iteratedDeriv_sub H.analytic.contDiffAt hn.contDiffAt, iteratedDeriv_comp_neg,
      neg_zero, smul_eq_mul, pow_succ, iteratedDeriv_succ', coeff hq, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at he
    apply mul_left_cancel₀ (show (k.factorial : ℝ) ≠ 0 by positivity)
    linear_combination -he
  filter_upwards [H.intervals] with r ⟨a,b,ha,hb,hl,hu,he⟩
  have hc : ContinuousOn (deriv v) (Icc (-a) b) :=
    fun t ht => (he t ht).1.deriv.continuousAt.continuousWithinAt
  obtain ⟨F,E,hF⟩ := exists_abs_cpow_expansion_of_hasFPowerSeriesAt ha hb
    (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hq
  refine ⟨fun z => F (n * z), ?_, fun z hz => ?_⟩
  · have heq : (fun k : ℕ => ((k : ℂ) + 1) * (p.coeff (k+1) : ℂ) / n) =
        fun k => (1 + (-1 : ℂ) ^ k) * (q.coeff k : ℂ) / n := by
      funext k
      congr 1
      exact_mod_cast profile k
    rw [heq]
    exact E.scale H.pos
  rw [(transport ha hb hl hu he z).2]
  exact hF _ (by simpa using hz)

end Cslib.MachineLearning
