/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Computability.CellProbe.Scheme
import CslibFrontier.Computability.QueryComplexity.YaoExpected
import CslibFrontier.Probability.Minimax.ExpectedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Expected-cost Yao for query trees and unbounded families of indexed schemes -/

set_option linter.privateModule false

open Cslib Convexity Cslib.QueryComplexity

-- No coordinate is queried, while outputs inhabit the infinite type ℕ.
example : zeroErrorComplexity (fun _ : Empty → Bool => (7 : ℕ)) = 0 := by
  refine le_antisymm (zeroErrorComplexity_le
    (RandomizedDecisionTree.computes_single (t := DecisionTree.leaf 7) (fun _ => rfl)
      le_rfl) ?_) zeroErrorComplexity_nonneg
  intro x
  simp

example (ν : StdSimplex ℝ (Empty → Bool)) :
    distributionalExpectedComplexity ν (fun _ => (7 : ℕ)) = 0 := by
  refine le_antisymm (distributionalExpectedComplexity_le
    (t := DecisionTree.leaf 7) (fun _ => rfl) (by simp)) ?_
  exact le_distributionalExpectedComplexity fun t _ => t.distributionalCost_nonneg ν

private def bitValue (x : Unit → Bool) : ℕ := if x () then 37 else 12
private def bitTree : DecisionTree Unit ℕ := .node () (.leaf 12) (.leaf 37)

private theorem bitTree_computes : bitTree.Computes bitValue := by
  intro x
  cases h : x () <;> simp [bitTree, bitValue, DecisionTree.eval_node, h]

private theorem bitValue_complexity : zeroErrorComplexity bitValue = 1 := by
  refine le_antisymm (zeroErrorComplexity_le
    (RandomizedDecisionTree.computes_single bitTree_computes le_rfl) ?_) ?_
  · intro x
    rw [RandomizedDecisionTree.expectedCost_single]
    simp [bitTree, DecisionTree.cost, DecisionTree.weightedCost_node]
  · apply one_le_zeroErrorComplexity
    exact ⟨fun _ => false, fun _ => true, by decide⟩

-- Obtain an optimal algorithm and a hard distribution at the concrete value 1.
example : ∃ (μ : RandomizedDecisionTree Unit ℕ) (ν : StdSimplex ℝ (Unit → Bool)),
    μ.Computes 0 bitValue ∧ (∀ x, μ.expectedCost x ≤ 1) ∧
      ∀ t : DecisionTree Unit ℕ, t.Computes bitValue → 1 ≤ t.distributionalCost ν := by
  simpa only [bitValue_complexity] using exists_optimal_expectedCost bitValue

example : (⨆ ν : StdSimplex ℝ (Unit → Bool),
    distributionalExpectedComplexity ν bitValue) = 1 :=
  (zeroErrorComplexity_eq_iSup_distributionalExpectedComplexity bitValue).symm.trans
    bitValue_complexity

-- Each distribution has an attained deterministic optimum, even with an infinite output type.
example (ν : StdSimplex ℝ (Unit → Bool)) : ∃ t : DecisionTree Unit ℕ,
    t.Computes bitValue ∧ t.distributionalCost ν = distributionalExpectedComplexity ν bitValue :=
  exists_computes_distributionalCost_eq ν bitValue

section CellProbe

open Cslib.CellProbe

-- The pure strategies are precisely the indexed schemes correct on the whole workload.
-- Randomness selects one such scheme before the operation sequence is revealed.
example {Op : Type*} {Result : Op → Type} {cells w : ℕ}
    (W : Set (List Op)) [Finite W] [Nonempty W]
    (good : List Op → List (Sigma Result) → Prop)
    (h : ∃ D : IndexedScheme Op Result cells w, ∀ xs ∈ W, good xs (D.runSeq xs).1) :
    ∃ (v : ℝ) (μ : StdSimplex ℝ (IndexedScheme Op Result cells w)) (ν : StdSimplex ℝ W),
      (∀ D ∈ μ.weights.support, ∀ xs ∈ W, good xs (D.runSeq xs).1) ∧
      (∀ xs ∈ W, μ.weights.sum (fun D p => p * (D.seqProbes xs : ℝ)) ≤ v) ∧
      ∀ D : IndexedScheme Op Result cells w, (∀ xs ∈ W, good xs (D.runSeq xs).1) →
        v ≤ ν.weights.sum (fun xs p => p * (D.seqProbes xs : ℝ)) := by
  let A := {D : IndexedScheme Op Result cells w // ∀ xs ∈ W, good xs (D.runSeq xs).1}
  obtain ⟨D, hD⟩ := h
  have : Nonempty A := ⟨D, hD⟩
  obtain ⟨v, ⟨⟨μ, hu⟩, _⟩, ⟨⟨ν, hl⟩, _⟩⟩ := Probability.exists_expectedCost_minimax ℝ
    fun (D : A) (xs : W) => D.val.seqProbes xs
  refine ⟨v, μ.map Subtype.val, ν, ?_, ?_, fun D hD => hl ⟨D, hD⟩⟩
  · intro D hD
    obtain ⟨s, _, rfl⟩ := StdSimplex.exists_of_mem_support_map hD
    exact s.property
  · intro xs hxs
    rw [StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    exact hu ⟨xs, hxs⟩

-- Two one-operation workloads. A scheme reads a single cell n times on its preferred
-- operation and twice more on the other. Only this restricted family competes in the game.
private def reads : ℕ → ProbeTree 1 1 Unit
  | 0 => pure ()
  | n + 1 => do
    let _ ← ProbeTree.read 0
    reads n

private theorem probes_reads (n : ℕ) (m : Mem 1 1) : (reads n).probes m = n := by
  induction n with
  | zero => simp [reads]
  | succ n ih => simp [reads, ih, Nat.add_comm]

private def scheme (a : ℕ × Bool) : IndexedScheme Bool (fun _ => Unit) 1 1 where
  init := zeroMem 1 1
  step _ x := reads (if x = a.2 then a.1 else a.1 + 2)

private def loss (a : ℕ × Bool) (x : Bool) := (scheme a).seqProbes [x]

private theorem loss_eq (a : ℕ × Bool) (x : Bool) :
    loss a x = if x = a.2 then a.1 else a.1 + 2 := by
  simp [loss, IndexedScheme.seqProbes, scheme, probes_reads]

-- No pure row attains the value.
example (a : ℕ × Bool) : ∃ x, 2 ≤ loss a x := by
  refine ⟨!a.2, ?_⟩
  simp [loss_eq]

-- The two uniform laws certify the value even with unbounded rows.
example :
    IsLeast {u | ∃ μ : StdSimplex ℝ (ℕ × Bool), ∀ x,
      μ.weights.sum (fun a w => w * (loss a x : ℝ)) ≤ u} 1 ∧
    IsGreatest {l | ∃ ν : StdSimplex ℝ Bool, ∀ a,
      l ≤ ν.weights.sum (fun x w => w * (loss a x : ℝ))} 1 := by
  obtain ⟨v, hv, hv'⟩ := Probability.exists_expectedCost_minimax ℝ loss
  suffices v = 1 by subst v; exact ⟨hv, hv'⟩
  refine le_antisymm (hv.2 ?_) (hv'.2 ?_)
  · refine ⟨(StdSimplex.barycenter : StdSimplex ℝ Bool).map (fun b => (0, b)), fun x => ?_⟩
    rw [StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _,
      Finsupp.sum_fintype _ _ fun _ => zero_mul _]
    cases x <;> norm_num [Fintype.sum_bool, StdSimplex.weights_barycenter_apply, loss_eq]
  · refine ⟨StdSimplex.barycenter, fun a => ?_⟩
    rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _]
    rcases a with ⟨n, b⟩
    cases b <;> norm_num [Fintype.sum_bool, StdSimplex.weights_barycenter_apply, loss_eq] <;>
      linarith [Nat.cast_nonneg (α := ℝ) n]

end CellProbe
