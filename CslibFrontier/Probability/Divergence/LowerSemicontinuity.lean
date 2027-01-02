/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Regular
import CslibFrontier.Probability.Divergence.Continuous
import CslibFrontier.Probability.Divergence.Quantization

/-!
# Lower semicontinuity of relative entropy
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

variable {X ι : Type*} [MeasurableSpace X] {l : Filter ι}
  {P Q : ProbabilityMeasure X} {p q : ι → ProbabilityMeasure X}

private lemma test_le_liminf {f : X → ℝ}
    (hp : Tendsto (fun i => ∫ x, f x ∂(p i : Measure X)) l (𝓝 (∫ x, f x ∂(P : Measure X))))
    (hq : Tendsto (fun i => ∫ x, Real.exp (f x) ∂(q i : Measure X)) l
      (𝓝 (∫ x, Real.exp (f x) ∂(Q : Measure X))))
    (hi : Integrable (fun x => Real.exp (f x)) (Q : Measure X))
    (h : ∀ i, ENNReal.ofReal ((∫ x, f x ∂(p i : Measure X)) -
      Real.log (∫ x, Real.exp (f x) ∂(q i : Measure X))) ≤
      klDiv (p i : Measure X) (q i : Measure X)) :
    ENNReal.ofReal ((∫ x, f x ∂(P : Measure X)) - Real.log (∫ x, Real.exp (f x) ∂(Q : Measure X))) ≤
      liminf (fun i => klDiv (p i : Measure X) (q i : Measure X)) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  exact (ENNReal.tendsto_ofReal (hp.sub (hq.log (integral_exp_pos hi).ne'))).liminf_eq.ge.trans
    (liminf_le_liminf (Eventually.of_forall h))

private lemma tendsto_simple_integral
    (hp : ∀ s, MeasurableSet s → Tendsto (fun i => (p i : Measure X) s) l
      (𝓝 ((P : Measure X) s))) (f : SimpleFunc X ℝ) :
    Tendsto (fun i => ∫ x, f x ∂(p i : Measure X)) l (𝓝 (∫ x, f x ∂(P : Measure X))) := by
  simp_rw [f.integral_eq_sum f.integrable_of_isFiniteMeasure]
  exact tendsto_finsetSum _ fun a _ =>
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (hp _ (f.measurableSet_fiber a))).smul tendsto_const_nhds

/-- Setwise version of [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 4.9, p. 78, equation (4.19). No topology on the sample space is needed. -/
theorem klDiv_le_liminf_of_setwise
    (hp : ∀ s, MeasurableSet s → Tendsto (fun i => (p i : Measure X) s) l
      (𝓝 ((P : Measure X) s)))
    (hq : ∀ s, MeasurableSet s → Tendsto (fun i => (q i : Measure X) s) l
      (𝓝 ((Q : Measure X) s))) :
    klDiv (P : Measure X) (Q : Measure X) ≤
      liminf (fun i => klDiv (p i : Measure X) (q i : Measure X)) l := by
  rw [klDiv_eq_iSup_simple]
  refine iSup_le fun f => test_le_liminf (f := f) (tendsto_simple_integral hp f)
    (tendsto_simple_integral hq (f.map Real.exp)) (f.map Real.exp).integrable_of_isFiniteMeasure
    fun i => ?_
  rw [klDiv_eq_iSup_simple]
  exact le_iSup_of_le f le_rfl

/-- Weak convergence version of [PolyanskiyWu2025], CUP prepublication
2024-08-16, Theorem 4.9, p. 78, equation (4.19). Both laws may vary. -/
theorem klDiv_le_liminf_of_tendsto [TopologicalSpace X] [BorelSpace X] [NormalSpace X]
    [((P : Measure X) + (Q : Measure X)).WeaklyRegular]
    (hp : Tendsto p l (𝓝 P)) (hq : Tendsto q l (𝓝 Q)) :
    klDiv (P : Measure X) (Q : Measure X) ≤
      liminf (fun i => klDiv (p i : Measure X) (q i : Measure X)) l := by
  rw [klDiv_eq_iSup_boundedContinuous]
  refine iSup_le fun f => ?_
  let g : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.exp (f x)) f.continuous.rexp (Real.exp ‖f‖) fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm x))
  refine test_le_liminf (f := f) (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp f)
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq g) (g.integrable (Q : Measure X))
    fun i => boundedContinuousTest_le_klDiv _ _ f

end Cslib.Probability
