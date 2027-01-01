/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# A standard Borel counterexample to continuous testing

The Sierpiński topology on `Prop` generates the full two-point σ-algebra, yet real
continuous functions cannot distinguish its points. This separates the measurable
standard Borel convention from regularity of the particular topology used for testing.
-/

open MeasureTheory InformationTheory Set Filter
open scoped Topology BoundedContinuousFunction

namespace Cslib.Probability

/-- Counterexample to [PolyanskiyWu2025, Theorem 4.6, (4.12)] with normality in the
sense of disjoint neighborhoods for disjoint closed sets. The space satisfies the
standard Borel convention on p. 2 but is not T₁. The example does not address the
convention that includes T₁ in normality. -/
public theorem sierpinski_klDiv_continuous_tests :
    letI : MeasurableSpace Prop := borel Prop
    NormalSpace Prop ∧ StandardBorelSpace Prop ∧
    klDiv (Measure.dirac True) (Measure.dirac False) = ⊤ ∧
    ∀ f : Prop →ᵇ ℝ, (∫ x, f x ∂Measure.dirac True) -
      Real.log (∫ x, Real.exp (f x) ∂Measure.dirac False) = 0 := by
  let : MeasurableSpace Prop := borel Prop
  have : BorelSpace Prop := ⟨rfl⟩
  have : MeasurableSingletonClass Prop := by
    constructor
    intro p
    by_cases hp : p
    · rw [eq_true hp]
      exact isOpen_singleton_true.measurableSet
    rw [eq_false hp, show ({False} : Set Prop) = {True}ᶜ by ext q; simp]
    exact isOpen_singleton_true.measurableSet.compl
  refine ⟨⟨?_⟩, inferInstance, klDiv_of_not_ac ?_, ?_⟩
  · intro s t hs ht hd
    have h {a : Set Prop} (ha : IsClosed a) (hn : a.Nonempty) : False ∈ a := by
      by_contra h
      have he := ha.isOpen_compl.mem_nhds (show False ∈ aᶜ from h)
      rw [nhds_false, mem_top] at he
      exact hn.ne_empty (by simpa using he)
    rcases s.eq_empty_or_nonempty with rfl | h₁
    · exact ⟨∅, univ, isOpen_empty, isOpen_univ, subset_rfl, subset_univ _, by simp⟩
    rcases t.eq_empty_or_nonempty with rfl | h₂
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, subset_rfl, by simp⟩
    exact (Set.disjoint_left.mp hd (h hs h₁) (h ht h₂)).elim
  · intro h
    have hh := h (show Measure.dirac False {True} = 0 by simp)
    simp at hh
  intro f
  have he : f True = f False := by
    have ht : Tendsto f (pure True) (𝓝 (f False)) :=
      (f.continuous.tendsto False).mono_left (by simp)
    exact tendsto_nhds_unique (tendsto_pure_nhds f True) ht
  rw [integral_dirac, integral_dirac, Real.log_exp, he, sub_self]

end Cslib.Probability
