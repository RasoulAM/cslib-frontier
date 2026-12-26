/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.Minimax.Value

/-!
# Expected-cost minimax with infinitely many strategies

A strategy pays a natural number on each input. Dickson's lemma makes the minimal realized
cost vectors on finitely many inputs a finite antichain. Choosing one strategy per vector
reduces the game to finite minimax, even if no common bound on costs is known.

This is an independent formulation of the zero-error case of Yao's principle [Yao1977].
Take the strategy type to consist of algorithms correct on the entire promise. The input
can depend on the law of the algorithm but is chosen before observing its random draw.
All mixtures have finite support. The proof gives no algorithm for finding the finite basis.

## Main results

* `Cslib.Probability.exists_min_expectedCost` gives a pure best response to any fixed input law.
* `Cslib.Probability.exists_expectedCost_minimax` attains both optimal guarantees at the same value.

## References

* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
-/

public section

open Convexity

namespace Cslib.Probability

/-- Choose one actual strategy per minimal profile. Even infinitely many strategies can
realize the same profile. -/
private theorem finite_representatives {A P : Type*} [PartialOrder P] [WellQuasiOrderedLE P]
    (f : A → P) : ∃ S : Set A, S.Finite ∧ ∀ a, ∃ b : S, f b ≤ f a := by
  let B := {p | Minimal (· ∈ Set.range f) p}
  have hB : B.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  let := hB.fintype
  choose rep hrep using fun b : B => b.property.1
  refine ⟨Set.range rep, Set.finite_range rep, fun a => ?_⟩
  obtain ⟨p, hp, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE (Set.range f)).exists_le_minimal
    (Set.mem_range_self a)
  exact ⟨⟨rep ⟨p, hmin⟩, Set.mem_range_self _⟩, (hrep ⟨p, hmin⟩).trans_le hp⟩

variable {A X K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A deterministic strategy minimizes the expected cost under any fixed finitely supported
input law. Only the coordinates in its support matter, so even the input type can be infinite. -/
theorem exists_min_expectedCost [Nonempty A] (cost : A → X → ℕ) (ν : StdSimplex K X) :
    ∃ a, ∀ b, (ν.weights.sum fun x w => w * (cost a x : K)) ≤
      ν.weights.sum fun x w => w * (cost b x : K) := by
  obtain ⟨S, hS, hle⟩ := finite_representatives fun a (x : ν.weights.support) => cost a x
  let := hS.fintype
  have : Nonempty S := (hle (Classical.arbitrary A)).nonempty
  obtain ⟨a, ha⟩ := Finite.exists_min fun a : S => ν.weights.sum fun x w => w * (cost a x : K)
  refine ⟨a, fun b => ?_⟩
  obtain ⟨s, hs⟩ := hle b
  exact (ha s).trans (Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs ⟨x, hx⟩)) (ν.weights_nonneg x))

/-- **Expected-cost minimax.** The least expected cost bound achievable simultaneously on
all inputs equals the greatest lower bound an input law can enforce against every pure
strategy. Both bounds are attained, over any linearly ordered field. -/
theorem exists_expectedCost_minimax (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Nonempty A] [Finite X] [Nonempty X] (cost : A → X → ℕ) :
    ∃ v : K,
      IsLeast {u | ∃ μ : StdSimplex K A, ∀ x, μ.weights.sum (fun a w => w * (cost a x : K)) ≤ u} v ∧
      IsGreatest {l | ∃ ν : StdSimplex K X, ∀ a, l ≤ ν.weights.sum
        (fun x w => w * (cost a x : K))} v := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨S, hS, hle⟩ := finite_representatives cost
  let := hS.fintype
  have : Nonempty S := (hle (Classical.arbitrary A)).nonempty
  obtain ⟨v, ⟨p, hp⟩, q, hq⟩ := exists_isMinimaxValue fun (a : S) x => (cost a x : K)
  have upper (x : X) : (p.map Subtype.val).weights.sum (fun a w => w * (cost a x : K)) ≤ v := by
    rw [StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _,
      Finsupp.sum_fintype _ _ fun _ => zero_mul _]
    exact hp x
  have lower (a : A) : v ≤ q.weights.sum (fun x w => w * (cost a x : K)) := by
    obtain ⟨b, hb⟩ := hle a
    rw [Finsupp.sum_fintype _ _ fun _ => zero_mul _]
    exact (hq b).trans (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb x)) (q.weights_nonneg x))
  refine ⟨v, ⟨⟨_, upper⟩, ?_⟩, ⟨⟨_, lower⟩, ?_⟩⟩
  · rintro _ ⟨μ, hμ⟩
    obtain ⟨a, _, ha⟩ := exists_mem_support_expectedLoss_le
      (fun a x => (cost a x : K)) μ q fun x _ => hμ x
    exact (lower a).trans ha
  · rintro _ ⟨ν, hν⟩
    obtain ⟨a, _, ha⟩ := exists_mem_support_expectedLoss_le
      (fun a x => (cost a x : K)) (p.map Subtype.val) ν fun x _ => upper x
    exact (hν a).trans ha

end Cslib.Probability
