/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ShannonCapacity
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Zero-error codes and graph capacity

Exercise 6.14 of [GuruswamiRudraSudan2025]. Independent sets are exactly the codebooks
that admit a decoder with zero error on each transmitted word.
-/

public section

namespace Cslib.Code

open Probability ForMathlib.SimpleGraph Filter
open scoped Topology

variable {X Y : Type*}

/-- Two distinct symbols are confusable when they have a possible output in common. -/
def confusionGraph (W : X → PMF Y) : SimpleGraph X where
  Adj a b := a ≠ b ∧ ∃ y, y ∈ (W a).support ∧ y ∈ (W b).support
  symm := ⟨fun _ _ ⟨h, y, ha, hb⟩ => ⟨h.symm, y, hb, ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Finite Y] (W : X → PMF Y) {n : ℕ}

/-- Independent uses of a channel correspond to the strong graph power. -/
theorem confusionGraph_pi (n : ℕ) :
    confusionGraph (fun x : Fin n → X => PMF.pi (W ∘ x)) = strongPow (confusionGraph W) n := by
  ext x z
  simp only [confusionGraph, strongPow_adj, PMF.mem_support_pi_iff, Function.comp_apply]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, hx, hz⟩ i
    exact or_iff_not_imp_left.mpr fun h => ⟨h, y i, hx i, hz i⟩
  · intro h
    have hc (i) : ∃ y, y ∈ (W (x i)).support ∧ y ∈ (W (z i)).support := by
      rcases h i with he | ha
      · obtain ⟨y, hy⟩ := (W (z i)).support_nonempty
        exact ⟨y, he.symm ▸ hy, hy⟩
      · exact ha.2
    choose y hy hz using hc
    exact ⟨y, hy, hz⟩

/-- Equation (6.24) at fixed length. The decoder may report failure off the channel support. -/
theorem exists_zero_error_iff_isIndepSet (C : Set (Fin n → X)) :
    (∃ D : (Fin n → Y) → Option (Fin n → X), ∀ x ∈ C,
      (PMF.pi (W ∘ x)).toOuterMeasure {y | D y ≠ some x} = 0) ↔
        (strongPow (confusionGraph W) n).IsIndepSet C := by
  classical
  rw [← confusionGraph_pi, SimpleGraph.isIndepSet_iff]
  simp only [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left, Set.mem_ofPred_eq,
    not_ne_iff]
  constructor
  · rintro ⟨D, h⟩ x hx z hz hne ⟨_, y, hy, hy'⟩
    exact hne (Option.some.inj ((h x hx hy).symm.trans (h z hz hy')))
  · intro h
    let P := fun y x => x ∈ C ∧ y ∈ (PMF.pi (W ∘ x)).support
    refine ⟨fun y => if hy : ∃ x, P y x then some hy.choose else none, fun x hx y hy => ?_⟩
    have he : ∃ z, P y z := ⟨x, hx, hy⟩
    simp only [dite_eq_left he]
    exact congrArg some (by
      by_contra hn
      exact h he.choose_spec.1 hx hn ⟨hn, y, he.choose_spec.2, hy⟩)

/-- The largest zero-error codebook has exactly the independence number of the graph power. -/
theorem isGreatest_zero_error_card [Finite X] (n : ℕ) :
    IsGreatest {k | ∃ (C : Finset (Fin n → X)), C.card = k ∧
      ∃ D : (Fin n → Y) → Option (Fin n → X), ∀ x ∈ C,
        (PMF.pi (W ∘ x)).toOuterMeasure {y | D y ≠ some x} = 0}
      (strongPow (confusionGraph W) n).indepNum := by
  obtain ⟨C, hC⟩ := (strongPow (confusionGraph W) n).exists_isNIndepSet_indepNum
  refine ⟨⟨C, hC.card_eq,
    (exists_zero_error_iff_isIndepSet W (↑C : Set (Fin n → X))).mpr hC.isIndepSet⟩, ?_⟩
  rintro _ ⟨S, rfl, h⟩
  exact ((exists_zero_error_iff_isIndepSet W (↑S : Set (Fin n → X))).mp h).card_le_indepNum

omit [Finite Y] in
/-- The limiting optimal zero-error rate in input symbols per use, Equation (6.24). -/
theorem tendsto_zero_error_rate [Finite X] [Nontrivial X] :
    Tendsto (fun k : ℕ => Real.logb (Nat.card X)
      (strongPow (confusionGraph W) (k + 1)).indepNum / (k + 1 : ℝ)) atTop
        (𝓝 (Real.logb (Nat.card X) (confusionGraph W).shannonCapacity)) := by
  have hp : (0 : ℝ) < (confusionGraph W).indepNum := by
    exact_mod_cast (confusionGraph W).one_le_indepNum
  have ht := (SimpleGraph.tendsto_shannonCapacity (G := confusionGraph W)).logb
    (b := (Nat.card X : ℝ)) (hp.trans_le (confusionGraph W).indepNum_le_shannonCapacity).ne'
  refine ht.congr fun k => ?_
  have hk : (0 : ℝ) < (strongPow (confusionGraph W) (k + 1)).indepNum := by
    exact_mod_cast (strongPow (confusionGraph W) (k + 1)).one_le_indepNum
  rw [Real.logb_rpow_eq_mul_logb_of_pos hk, div_eq_inv_mul]

end Cslib.Code
