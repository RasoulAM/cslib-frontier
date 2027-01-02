/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
import CslibFrontier.Foundations.Topology.CountableRefinement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous tests on a normal standard Borel space

Under the continuum hypothesis, change the topology of the real line without
changing its Borel sets. Every continuous function is then constant off a
countable set, with value given by evaluation at zero.
-/

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter Set Cardinal
open scoped ENNReal Topology BoundedContinuousFunction

private theorem continuous_ae_const {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (Q : Measure X) [NullSingletonClass Q] (x : X)
    (h : ∀ s : Set X, IsOpen s → x ∈ s → sᶜ.Countable) (f : X →ᵇ ℝ) :
    ∀ᵐ y ∂Q, f y = f x := by
  obtain ⟨u, -, hu, he⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hm (n : ℕ) : ∀ᵐ y ∂Q, dist (f y) (f x) < u n := by
    rw [ae_iff]
    exact (h _ (Metric.isOpen_ball.preimage f.continuous)
      (Metric.mem_ball_self (hu n))).measure_zero Q
  filter_upwards [ae_all_iff.mpr hm] with y hy
  exact dist_le_zero.mp (ge_of_tendsto he (Eventually.of_forall fun n => (hy n).le))

/-- Original counterexample under the continuum hypothesis to
[PolyanskiyWu2025, Theorem 4.6, (4.12)], CUP prepublication 2024-08-16, p. 72.
Even with T₁ separation and the standing standard Borel assumption on p. 2,
normality need not suffice. This does not give an unconditional counterexample. -/
public theorem exists_t4_standardBorel_infinite_klDiv_zero_continuous_tests
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X),
      T4Space X ∧ BorelSpace X ∧ StandardBorelSpace X ∧
      ∃ P Q : Measure X, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
        klDiv P Q = ⊤ ∧ ∀ f : X →ᵇ ℝ,
          (∫ x, f x ∂P) - Real.log (∫ x, Real.exp (f x) ∂Q) = 0 := by
  have hReal : StandardBorelSpace ℝ := inferInstance
  obtain ⟨t, ht, hb, h⟩ := Cslib.ForMathlib.exists_t4_borel_cocountable ch
  let Q := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure Q := ⟨by simp [Q, Real.volume_Ioc]⟩
  refine ⟨ℝ, t, inferInstance, ht, hb, hReal, Measure.dirac 0, Q,
    inferInstance, inferInstance, klDiv_of_not_ac ?_, ?_⟩
  · intro hac
    simpa using hac (measure_singleton (μ := Q) 0)
  intro f
  have he : (fun y => Real.exp (f y)) =ᵐ[Q] fun _ => Real.exp (f 0) :=
    (@continuous_ae_const ℝ t _ Q _ 0 h f).mono fun _ hy => congrArg Real.exp hy
  rw [integral_dirac, integral_congr_ae he, integral_const, probReal_univ, one_smul,
    Real.log_exp, sub_self]

end Cslib.Probability
