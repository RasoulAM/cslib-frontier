/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ReadOnce
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
import CslibFrontier.Computability.DecisionTree.Composition
import Mathlib.Data.Finset.Piecewise
import Mathlib.Geometry.Convex.ConvexSpace.Module
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directional evaluation of binary read-once formulas

At an AND (respectively OR), finish the first child before querying the second, and skip the
second if the first is false (respectively true). Each child tree is sampled independently
from its fixed distribution, independently of the order coin. The strategy is indexed by the
formula and compiles to a zero-error randomized decision tree. For each output bit, we measure
the largest expected number of queries reached by the tree over assignments giving that bit.
On a read-once formula the same strategy minimizes both costs. This does not claim optimality
over unrestricted decision trees, arbitrary correlated mixtures of deterministic directional
trees, or strategies that choose their child algorithms according to the order.

## Main definitions

* `Cslib.Circuits.Boolean.PosFormula.DirectionalStrategy`: one order coin at each gate.
* `Cslib.Circuits.Boolean.PosFormula.directionalBudget`: the two recursive costs.

## Main results

* `Cslib.Circuits.Boolean.PosFormula.exists_directional_optimal`: simultaneous attainment and
  the two lower bounds against every directional strategy.
* `Cslib.Circuits.Boolean.PosFormula.directionalBudget_var`,
  `Cslib.Circuits.Boolean.PosFormula.directionalBudget_and`, and
  `Cslib.Circuits.Boolean.PosFormula.directionalBudget_or`: the leaf and gate recurrences.
* `Cslib.Circuits.Boolean.PosFormula.DirectionalStrategy.computes`: zero-error correctness.

## References

* [Amano, CJTCS 2011, §3, Theorem 3.1, p. 4][Amano2011Directional]: binary recurrence and
  simultaneous attainment.
* [Saks and Wigderson, FOCS 1986][SaksWigderson1986]: origin of the directional method.
-/

namespace Cslib.QueryComplexity

open Convexity
open scoped BigOperators

private def gateValue (stop u v : Bool) : Bool :=
  cond stop (u || v) (u && v)

private theorem gateValue_eq (stop u v : Bool) :
    gateValue stop u v = if u = stop then stop else v := by
  cases stop <;> cases u <;> cases v <;> rfl

private theorem gateValue_comm (stop u v : Bool) :
    gateValue stop u v = gateValue stop v u := by
  cases stop <;> cases u <;> cases v <;> rfl

private def runFirst {ι : Type*} (stop : Bool) (l r : DecisionTree ι Bool) : DecisionTree ι Bool :=
  l.bind fun b => if b = stop then .leaf stop else r

private theorem eval_runFirst {ι : Type*} (stop : Bool) (l r : DecisionTree ι Bool) (x : ι → Bool) :
    (runFirst stop l r).eval x = gateValue stop (l.eval x) (r.eval x) := by
  simp only [runFirst, DecisionTree.eval_bind, gateValue_eq]
  split <;> simp_all

private theorem cost_runFirst {ι : Type*} (stop : Bool) (l r : DecisionTree ι Bool) (x : ι → Bool) :
    ((runFirst stop l r).cost x : ℝ) =
      (l.cost x : ℝ) + if l.eval x = stop then 0 else (r.cost x : ℝ) := by
  simp only [runFirst, DecisionTree.cost, DecisionTree.weightedCost_bind, Nat.cast_add]
  split <;> simp_all

/-- Independently draw the two fixed child trees and use `p` as the probability of left first. -/
private noncomputable def gateMix {ι : Type*} (stop : Bool) (p : Set.Icc (0 : ℝ) 1)
    (L R : RandomizedDecisionTree ι Bool) : RandomizedDecisionTree ι Bool :=
  L.iConvexComb fun l => R.iConvexComb fun r =>
    convexCombPair (p : ℝ) (1 - p) p.property.1 (sub_nonneg.mpr p.property.2) (by ring)
      (.single (runFirst stop l r)) (.single (runFirst stop r l))

private theorem average_gateMix {ι : Type*} (stop : Bool) (p : Set.Icc (0 : ℝ) 1)
    (L R : RandomizedDecisionTree ι Bool) (k : DecisionTree ι Bool → ℝ) :
    (gateMix stop p L R).iConvexComb k =
      L.iConvexComb fun l => R.iConvexComb fun r =>
        (p : ℝ) * k (runFirst stop l r) + (1 - p) * k (runFirst stop r l) := by
  let F := StdSimplex.affineMapMk (R := ℝ) k
  change F (gateMix stop p L R) = _
  simp only [gateMix, F.isAffineMap.map_iConvexComb, Function.comp_def,
    F.isAffineMap.map_convexCombPair, convexCombPair_eq_sum, smul_eq_mul, F,
    StdSimplex.affineMapMk_single]

private theorem gateMix_computes {ι : Type*} (stop : Bool) (p : Set.Icc (0 : ℝ) 1)
    {L R : RandomizedDecisionTree ι Bool} {f g : (ι → Bool) → Bool}
    (hL : L.Computes 0 f) (hR : R.Computes 0 g) :
    (gateMix stop p L R).Computes 0 (fun x => gateValue stop (f x) (g x)) := by
  intro x
  let k := fun (t : DecisionTree ι Bool) =>
    if t.eval x = gateValue stop (f x) (g x) then (0 : ℝ) else 1
  have hk : (gateMix stop p L R).iConvexComb k =
      (gateMix stop p L R).errorProb (fun x => gateValue stop (f x) (g x)) x := by
    simp only [iConvexComb_eq_sum, smul_eq_mul, RandomizedDecisionTree.errorProb_eq_sum, k]
  rw [← hk, average_gateMix]
  apply le_of_eq
  calc
    _ = L.iConvexComb (fun _ => (0 : ℝ)) := by
      refine iConvexComb_congr rfl fun l hl => ?_
      calc
        _ = R.iConvexComb (fun _ => (0 : ℝ)) := by
          refine iConvexComb_congr rfl fun r hr => ?_
          have hl' := (RandomizedDecisionTree.computes_zero_iff.mp hL l
            (Finsupp.mem_support_iff.mpr hl)) x
          have hr' := (RandomizedDecisionTree.computes_zero_iff.mp hR r
            (Finsupp.mem_support_iff.mpr hr)) x
          have hcomm := gateValue_comm stop (g x) (f x)
          simp [k, eval_runFirst, hl', hr', hcomm]
        _ = 0 := iConvexComb_const R 0
    _ = 0 := iConvexComb_const L 0

private theorem average_mul_add {α : Type*} (w : StdSimplex ℝ α) (u : α → ℝ) (a b : ℝ) :
    w.iConvexComb (fun i => a * u i + b) = a * w.iConvexComb u + b := by
  have htotal : ∑ i ∈ w.weights.support, w.weights i = 1 := w.total
  simp only [iConvexComb_eq_sum, smul_eq_mul, Finsupp.sum, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ a, ← Finset.mul_sum, ← Finset.sum_mul, htotal, one_mul]

/-- A child is visited unless the other child is tried first and returns the stopping value. -/
private theorem expectedCost_gateMix {ι : Type*} (stop : Bool) (p : Set.Icc (0 : ℝ) 1)
    {L R : RandomizedDecisionTree ι Bool} {f g : (ι → Bool) → Bool}
    (hL : L.Computes 0 f) (hR : R.Computes 0 g) (x : ι → Bool) :
    (gateMix stop p L R).expectedCost x =
      (if g x = stop then (p : ℝ) else 1) * L.expectedCost x +
      (if f x = stop then 1 - (p : ℝ) else 1) * R.expectedCost x := by
  let a := if g x = stop then (p : ℝ) else 1
  let b := if f x = stop then 1 - (p : ℝ) else 1
  let cost := fun t : DecisionTree ι Bool => (t.cost x : ℝ)
  have avg (w : RandomizedDecisionTree ι Bool) : w.iConvexComb cost = w.expectedCost x := by
    simp only [iConvexComb_eq_sum, smul_eq_mul, RandomizedDecisionTree.expectedCost_eq_sum, cost]
  rw [← avg, average_gateMix]
  have h :
      (L.iConvexComb fun l => R.iConvexComb fun r =>
        (p : ℝ) * cost (runFirst stop l r) + (1 - p) * cost (runFirst stop r l)) =
      L.iConvexComb fun l => R.iConvexComb fun r => b * cost r + a * cost l := by
    refine iConvexComb_congr rfl fun l hl => iConvexComb_congr rfl fun r hr => ?_
    have hl' := (RandomizedDecisionTree.computes_zero_iff.mp hL l
      (Finsupp.mem_support_iff.mpr hl)) x
    have hr' := (RandomizedDecisionTree.computes_zero_iff.mp hR r
      (Finsupp.mem_support_iff.mpr hr)) x
    dsimp only [cost, a, b]
    rw [cost_runFirst, cost_runFirst, hl', hr']
    split_ifs <;> ring
  rw [h]
  simp only [average_mul_add, avg]
  change L.iConvexComb (fun l => b * R.expectedCost x + a * cost l) = _
  simp only [add_comm (b * R.expectedCost x), average_mul_add, avg, a, b]

private noncomputable def splitPoint (a b c d : ℝ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one ((a + d - b) / (c + d))

private noncomputable def shortBudget (a b c d : ℝ) : ℝ :=
  max (max a b) ((a * c + b * d + c * d) / (c + d))

private theorem shortBudget_le {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : 0 < c + d) (p : Set.Icc (0 : ℝ) 1) :
    shortBudget a b c d ≤ max (a + (1 - (p : ℝ)) * d) (b + (p : ℝ) * c) := by
  unfold shortBudget
  refine max_le (max_le ?_ ?_) ?_
  · exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr p.property.2) hd)).trans
      (le_max_left ..)
  · exact (le_add_of_nonneg_right (mul_nonneg p.property.1 hc)).trans (le_max_right ..)
  · apply (div_le_iff₀ hcd).2
    calc
      a * c + b * d + c * d = (a + (1 - (p : ℝ)) * d) * c + (b + (p : ℝ) * c) * d := by ring
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) hc)
          (mul_le_mul_of_nonneg_right (le_max_right ..) hd)

private theorem splitPoint_optimal {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c + d) :
    let p : ℝ := splitPoint a b c d
    max (a + (1 - p) * d) (b + p * c) = shortBudget a b c d := by
  let q := (a + d - b) / (c + d)
  let m := (a * c + b * d + c * d) / (c + d)
  have hl : a + (1 - q) * d = m := by
    dsimp only [q, m]
    field_simp [hcd.ne']
    ring
  have hr : b + q * c = m := by
    dsimp only [q, m]
    field_simp [hcd.ne']
    ring
  have ha : a ≤ shortBudget a b c d := (le_max_left ..).trans (le_max_left ..)
  have hb : b ≤ shortBudget a b c d := (le_max_right ..).trans (le_max_left ..)
  have hm : m ≤ shortBudget a b c d := le_max_right ..
  refine le_antisymm ?_ (shortBudget_le hc hd hcd _)
  change max (a + (1 - ((Set.projIcc 0 1 zero_le_one q : Set.Icc (0 : ℝ) 1) : ℝ)) * d)
    (b + (Set.projIcc 0 1 zero_le_one q : ℝ) * c) ≤ shortBudget a b c d
  by_cases h0 : q ≤ 0
  · rw [Set.projIcc_of_le_left zero_le_one h0]
    change max (a + (1 - 0) * d) (b + 0 * c) ≤ shortBudget a b c d
    refine max_le ?_ (by simpa only [zero_mul, add_zero] using hb)
    exact (add_le_add (le_refl a) (mul_le_mul_of_nonneg_right (sub_le_sub_left h0 1) hd)).trans
      (hl.le.trans hm)
  by_cases h1 : 1 ≤ q
  · rw [Set.projIcc_of_right_le zero_le_one h1]
    change max (a + (1 - 1) * d) (b + 1 * c) ≤ shortBudget a b c d
    refine max_le (by simpa only [sub_self, zero_mul, add_zero] using ha) ?_
    exact (add_le_add (le_refl b) (mul_le_mul_of_nonneg_right h1 hc)).trans (hr.le.trans hm)
  · rw [Set.projIcc_of_mem zero_le_one ⟨le_of_not_ge h0, le_of_not_ge h1⟩]
    exact max_le (hl.le.trans hm) (hr.le.trans hm)

/-- The two conditioned budgets at a fixed left-first probability. -/
private noncomputable def gateBudget (stop : Bool) (p : Set.Icc (0 : ℝ) 1) (A B : Bool → ℝ)
    (v : Bool) : ℝ :=
  if v = stop then max (A stop + (1 - (p : ℝ)) * B (!stop)) (B stop + (p : ℝ) * A (!stop))
  else A (!stop) + B (!stop)

private theorem expectedCost_gateMix_le_gateBudget {ι : Type*} (stop : Bool)
    (p : Set.Icc (0 : ℝ) 1)
    {L R : RandomizedDecisionTree ι Bool} {f g : (ι → Bool) → Bool} (A B : Bool → ℝ)
    (hL : L.Computes 0 f) (hR : R.Computes 0 g)
    (hA : ∀ x, L.expectedCost x ≤ A (f x)) (hB : ∀ x, R.expectedCost x ≤ B (g x))
    (hA0 : 0 ≤ A (!stop)) (hB0 : 0 ≤ B (!stop)) (x : ι → Bool) :
    (gateMix stop p L R).expectedCost x ≤ gateBudget stop p A B (gateValue stop (f x) (g x)) := by
  have hp0 := p.property.1
  have hp1 := p.property.2
  rw [expectedCost_gateMix stop p hL hR x]
  have h₁ := hA x
  have h₂ := hB x
  by_cases hl : f x = stop <;> by_cases hr : g x = stop
  · rw [hl] at h₁
    rw [hr] at h₂
    simp only [gateValue_eq, hl, hr, gateBudget, ite_true]
    calc
      _ ≤ (p : ℝ) * max (A stop) (B stop) + (1 - (p : ℝ)) * max (A stop) (B stop) :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁.trans (le_max_left ..)) hp0)
          (mul_le_mul_of_nonneg_left (h₂.trans (le_max_right ..)) (sub_nonneg.mpr hp1))
      _ = max (A stop) (B stop) := by ring
      _ ≤ _ := max_le
        ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp1) hB0)).trans (le_max_left ..))
        ((le_add_of_nonneg_right (mul_nonneg hp0 hA0)).trans (le_max_right ..))
  · rw [hl] at h₁
    rw [Bool.eq_not_of_ne hr] at h₂
    simp only [gateValue_eq, hl, gateBudget, ite_true, ite_eq_right hr, one_mul]
    exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp1))).trans (le_max_left ..)
  · rw [Bool.eq_not_of_ne hl] at h₁
    rw [hr] at h₂
    simp only [gateValue_eq, ite_eq_right hl, hr, gateBudget, ite_true, one_mul]
    simpa only [add_comm] using
      (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ hp0)).trans
        (le_max_right (A stop + (1 - (p : ℝ)) * B (!stop)) _)
  · rw [Bool.eq_not_of_ne hl] at h₁
    rw [Bool.eq_not_of_ne hr] at h₂
    simp only [gateValue_eq, gateBudget, ite_eq_right hl, ite_eq_right hr, one_mul]
    exact add_le_add h₁ h₂

/-- At fixed order probability, joint lower witnesses suffice; the child costs need not be
optimal or even attain the supplied budgets exactly. -/
private theorem exists_gateBudget_le_expectedCost {ι : Type*} (stop : Bool)
    (p : Set.Icc (0 : ℝ) 1)
    {L R : RandomizedDecisionTree ι Bool} {f g : (ι → Bool) → Bool} (A B : Bool → ℝ)
    (hL : L.Computes 0 f) (hR : R.Computes 0 g)
    (joint : ∀ u v, ∃ x, f x = u ∧ g x = v ∧ A u ≤ L.expectedCost x ∧ B v ≤ R.expectedCost x)
    (z : Bool) :
    ∃ x, gateValue stop (f x) (g x) = z ∧
      gateBudget stop p A B z ≤ (gateMix stop p L R).expectedCost x := by
  by_cases hz : z = stop
  · subst z
    rw [gateBudget, ite_eq_left rfl]
    rcases le_total (A stop + (1 - (p : ℝ)) * B (!stop)) (B stop + (p : ℝ) * A (!stop))
      with h | h
    · obtain ⟨x, hl, hr, hla, hrb⟩ := joint (!stop) stop
      refine ⟨x, by simp [gateValue_eq, hl, hr], ?_⟩
      rw [expectedCost_gateMix stop p hL hR x, max_eq_right h]
      simpa [hl, hr, add_comm] using add_le_add hrb (mul_le_mul_of_nonneg_left hla p.property.1)
    · obtain ⟨x, hl, hr, hla, hrb⟩ := joint stop (!stop)
      refine ⟨x, by simp [gateValue_eq, hl], ?_⟩
      rw [expectedCost_gateMix stop p hL hR x, max_eq_left h]
      simpa [hl, hr] using
        add_le_add hla (mul_le_mul_of_nonneg_left hrb (sub_nonneg.mpr p.property.2))
  · obtain ⟨x, hl, hr, hla, hrb⟩ := joint (!stop) (!stop)
    have hx : gateValue stop (f x) (g x) = z := by
      simp [gateValue_eq, hl, hr, Bool.eq_not_of_ne hz]
    refine ⟨x, hx, ?_⟩
    rw [gateBudget, ite_eq_right hz, expectedCost_gateMix stop p hL hR x]
    simpa [hl, hr] using add_le_add hla hrb

private noncomputable def gateOrder (stop : Bool) (A B : Bool → ℝ) : Set.Icc (0 : ℝ) 1 :=
  splitPoint (A stop) (B stop) (A (!stop)) (B (!stop))

private noncomputable def optimalGateBudget (stop : Bool) (A B : Bool → ℝ) (z : Bool) : ℝ :=
  if z = stop then shortBudget (A stop) (B stop) (A (!stop)) (B (!stop)) else A (!stop) + B (!stop)

private theorem gateBudget_gateOrder {stop : Bool} {A B : Bool → ℝ}
    (hc : 0 ≤ A (!stop)) (hd : 0 ≤ B (!stop)) (hpos : 0 < A (!stop) + B (!stop)) (z : Bool) :
    gateBudget stop (gateOrder stop A B) A B z = optimalGateBudget stop A B z := by
  simp only [gateBudget, gateOrder, optimalGateBudget, splitPoint_optimal hc hd hpos]

private theorem optimalGateBudget_le_gateBudget {stop : Bool} {A B : Bool → ℝ}
    (hc : 0 ≤ A (!stop)) (hd : 0 ≤ B (!stop)) (hpos : 0 < A (!stop) + B (!stop))
    (p : Set.Icc (0 : ℝ) 1) (z : Bool) :
    optimalGateBudget stop A B z ≤ gateBudget stop p A B z := by
  simp only [optimalGateBudget, gateBudget]
  split_ifs
  · exact shortBudget_le hc hd hpos p
  · exact le_rfl

end Cslib.QueryComplexity

public section

namespace Cslib.Circuits.Boolean.PosFormula

open Cslib.QueryComplexity RandomizedDecisionTree

variable {n : ℕ}

/-- A directional strategy has one fixed strategy for each child and a left-first probability
at each binary gate. The child trees are sampled independently of each other and of the order
coin, and both orders use the same child strategies. -/
inductive DirectionalStrategy : PosFormula n → Type where
  /-- Read the variable at the leaf. -/
  | var (i : Fin n) : DirectionalStrategy (.var i)
  /-- At conjunction, use the order coin and stop after the first `false`. -/
  | and {L R : PosFormula n} (leftFirst : Set.Icc (0 : ℝ) 1)
      (left : DirectionalStrategy L) (right : DirectionalStrategy R) :
      DirectionalStrategy (.and L R)
  /-- At disjunction, use the order coin and stop after the first `true`. -/
  | or {L R : PosFormula n} (leftFirst : Set.Icc (0 : ℝ) 1)
      (left : DirectionalStrategy L) (right : DirectionalStrategy R) :
      DirectionalStrategy (.or L R)

namespace DirectionalStrategy

/-- Compile a directional strategy to a finite mixture of decision trees, drawing the two fixed
child trees and the order coin independently at each gate. -/
noncomputable def toRandomizedTree : {F : PosFormula n} → DirectionalStrategy F →
    RandomizedDecisionTree (Fin n) Bool
  | _, .var i => .single (.node i (.leaf false) (.leaf true))
  | _, .and p l r => gateMix false p l.toRandomizedTree r.toRandomizedTree
  | _, .or p l r => gateMix true p l.toRandomizedTree r.toRandomizedTree

/-- The compiled strategy evaluates the formula without error, even with repeated variables. -/
theorem computes {F : PosFormula n} (s : DirectionalStrategy F) :
    s.toRandomizedTree.Computes 0 F.eval := by
  induction s with
  | var i =>
    refine computes_single (fun x => ?_) le_rfl
    simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, eval_var]
    cases x i <;> rfl
  | and p _ _ ihL ihR => exact gateMix_computes false p ihL ihR
  | or p _ _ ihL ihR => exact gateMix_computes true p ihL ihR

private theorem expectedCost_var (i : Fin n) (x : Fin n → Bool) :
    (DirectionalStrategy.var i).toRandomizedTree.expectedCost x = 1 := by
  simp only [toRandomizedTree, expectedCost_single, DecisionTree.cost_node, DecisionTree.cost_leaf]
  cases x i <;> simp

private theorem expectedCost_eq_of_eq_on_leafSupport {F : PosFormula n} (s : DirectionalStrategy F)
    {x y : Fin n → Bool} (h : ∀ i ∈ F.leafSupport, x i = y i) :
    s.toRandomizedTree.expectedCost x = s.toRandomizedTree.expectedCost y := by
  induction s with
  | var i => rw [expectedCost_var i x, expectedCost_var i y]
  | @and L R p l r ihL ihR | @or L R p l r ihL ihR =>
    simp only [leafSupport_and, leafSupport_or] at h
    have hL : ∀ i ∈ L.leafSupport, x i = y i := fun i hi => h i (Finset.mem_union_left _ hi)
    have hR : ∀ i ∈ R.leafSupport, x i = y i := fun i hi => h i (Finset.mem_union_right _ hi)
    simp only [toRandomizedTree, expectedCost_gateMix _ p l.computes r.computes,
      L.eval_eq_of_eq_on_leafSupport hL, R.eval_eq_of_eq_on_leafSupport hR, ihL hL, ihR hR]

end DirectionalStrategy

/-- The worst-case directional query budgets by output. At a leaf both are one. At a gate the
continuing-output budget is the sum; the stopping-output budget minimizes the larger cost of
the two single-stopping-child cases. -/
noncomputable def directionalBudget : PosFormula n → Bool → ℝ
  | .var _, _ => 1
  | .and L R, z => optimalGateBudget false L.directionalBudget R.directionalBudget z
  | .or L R, z => optimalGateBudget true L.directionalBudget R.directionalBudget z

@[simp] theorem directionalBudget_var (i : Fin n) (z : Bool) :
    (var i).directionalBudget z = 1 := by rw [directionalBudget]

/-- The conjunction recurrence, with `a, b` the false-output budgets and `c, d` the true ones. -/
theorem directionalBudget_and (L R : PosFormula n) (z : Bool) :
    let a := L.directionalBudget false
    let b := R.directionalBudget false
    let c := L.directionalBudget true
    let d := R.directionalBudget true
    (L.and R).directionalBudget z =
      cond z (c + d) (max (max a b) ((a * c + b * d + c * d) / (c + d))) := by
  cases z <;> rfl

/-- The disjunction recurrence exchanges the roles of the true and false outputs. -/
theorem directionalBudget_or (L R : PosFormula n) (z : Bool) :
    let a := L.directionalBudget true
    let b := R.directionalBudget true
    let c := L.directionalBudget false
    let d := R.directionalBudget false
    (L.or R).directionalBudget z =
      cond z (max (max a b) ((a * c + b * d + c * d) / (c + d))) (c + d) := by
  cases z <;> rfl

private theorem one_le_directionalBudget (F : PosFormula n) (z : Bool) :
    1 ≤ F.directionalBudget z := by
  induction F generalizing z with
  | var i => simp
  | and L R ihL ihR | or L R ihL ihR =>
    simp only [directionalBudget, optimalGateBudget]
    split
    · exact (ihL _).trans ((le_max_left ..).trans (le_max_left ..))
    · exact (ihL _).trans (le_add_of_nonneg_right (zero_le_one.trans (ihR _)))

private noncomputable def bestDirectional : (F : PosFormula n) → DirectionalStrategy F
  | .var i => .var i
  | .and L R => .and (gateOrder false L.directionalBudget R.directionalBudget)
      (bestDirectional L) (bestDirectional R)
  | .or L R => .or (gateOrder true L.directionalBudget R.directionalBudget)
      (bestDirectional L) (bestDirectional R)

private theorem directionalBudget_pos (F : PosFormula n) (z : Bool) :
    0 < F.directionalBudget z := zero_lt_one.trans_le (one_le_directionalBudget F z)

private theorem bestDirectional_expectedCost_le (F : PosFormula n) (x : Fin n → Bool) :
    (bestDirectional F).toRandomizedTree.expectedCost x ≤ F.directionalBudget (F.eval x) := by
  have atGate (stop : Bool) (L R : PosFormula n) (x : Fin n → Bool)
      (hL : ∀ y, (bestDirectional L).toRandomizedTree.expectedCost y ≤
        L.directionalBudget (L.eval y))
      (hR : ∀ y, (bestDirectional R).toRandomizedTree.expectedCost y ≤
        R.directionalBudget (R.eval y)) :
      (gateMix stop (gateOrder stop L.directionalBudget R.directionalBudget)
        (bestDirectional L).toRandomizedTree
        (bestDirectional R).toRandomizedTree).expectedCost x ≤
        optimalGateBudget stop L.directionalBudget R.directionalBudget
          (gateValue stop (L.eval x) (R.eval x)) := by
    have h₁ := directionalBudget_pos L (!stop)
    have h₂ := directionalBudget_pos R (!stop)
    rw [← gateBudget_gateOrder h₁.le h₂.le (add_pos h₁ h₂)]
    exact expectedCost_gateMix_le_gateBudget stop _ _ _ (bestDirectional L).computes
      (bestDirectional R).computes hL hR h₁.le h₂.le x
  induction F generalizing x with
  | var i => rw [bestDirectional, DirectionalStrategy.expectedCost_var, directionalBudget_var]
  | and L R ihL ihR =>
    simpa only [bestDirectional, DirectionalStrategy.toRandomizedTree, directionalBudget, eval_and,
      gateValue, Bool.cond_false]
      using atGate false L R x ihL ihR
  | or L R ihL ihR =>
    simpa only [bestDirectional, DirectionalStrategy.toRandomizedTree, directionalBudget, eval_or,
      gateValue, Bool.cond_true]
      using atGate true L R x ihL ihR

/-- Glue lower witnesses on disjoint leaf supports. Evaluation and cost both survive gluing. -/
private theorem jointLower {L R : PosFormula n} (hdisj : Disjoint L.leafSupport R.leafSupport)
    (l : DirectionalStrategy L) (r : DirectionalStrategy R)
    (hL : ∀ b, ∃ x, L.eval x = b ∧ L.directionalBudget b ≤ l.toRandomizedTree.expectedCost x)
    (hR : ∀ b, ∃ x, R.eval x = b ∧ R.directionalBudget b ≤ r.toRandomizedTree.expectedCost x)
    (u v : Bool) :
    ∃ x, L.eval x = u ∧ R.eval x = v ∧ L.directionalBudget u ≤ l.toRandomizedTree.expectedCost x ∧
      R.directionalBudget v ≤ r.toRandomizedTree.expectedCost x := by
  obtain ⟨xL, heL, hcL⟩ := hL u
  obtain ⟨xR, heR, hcR⟩ := hR v
  let x := L.leafSupport.piecewise xL xR
  have onL : ∀ i ∈ L.leafSupport, x i = xL i := fun _ hi => Finset.piecewise_eq_of_mem _ _ _ hi
  have onR : ∀ i ∈ R.leafSupport, x i = xR i := fun _ hi =>
    Finset.piecewise_eq_of_notMem _ _ _ fun h => Finset.disjoint_left.mp hdisj h hi
  exact ⟨x, (L.eval_eq_of_eq_on_leafSupport onL).trans heL,
    (R.eval_eq_of_eq_on_leafSupport onR).trans heR,
    (l.expectedCost_eq_of_eq_on_leafSupport onL).symm ▸ hcL,
    (r.expectedCost_eq_of_eq_on_leafSupport onR).symm ▸ hcR⟩

private theorem exists_directionalBudget_le_expectedCost {F : PosFormula n} (hF : F.IsReadOnce)
    (s : DirectionalStrategy F) (z : Bool) :
    ∃ x, F.eval x = z ∧ F.directionalBudget z ≤ s.toRandomizedTree.expectedCost x := by
  induction s generalizing z with
  | var i =>
    exact ⟨fun _ => z, rfl, by rw [DirectionalStrategy.expectedCost_var, directionalBudget_var]⟩
  | @and L R p l r ihL ihR | @or L R p l r ihL ihR =>
    simp only [isReadOnce_and, isReadOnce_or] at hF
    obtain ⟨hL, hR, hdisj⟩ := hF
    have atGate (stop : Bool) :
        ∃ x, gateValue stop (L.eval x) (R.eval x) = z ∧
          optimalGateBudget stop L.directionalBudget R.directionalBudget z ≤
            (gateMix stop p l.toRandomizedTree r.toRandomizedTree).expectedCost x := by
      obtain ⟨x, hx, h⟩ := exists_gateBudget_le_expectedCost stop p _ _ l.computes r.computes
        (jointLower hdisj l r (ihL hL) (ihR hR)) z
      have h₁ := directionalBudget_pos L (!stop)
      have h₂ := directionalBudget_pos R (!stop)
      exact ⟨x, hx, (optimalGateBudget_le_gateBudget h₁.le h₂.le (add_pos h₁ h₂) p z).trans h⟩
    first | exact atGate false | exact atGate true

private theorem bestDirectional_isGreatest (F : PosFormula n) (hF : F.IsReadOnce) (z : Bool) :
    IsGreatest ((bestDirectional F).toRandomizedTree.expectedCost '' {x | F.eval x = z})
      (F.directionalBudget z) := by
  constructor
  · obtain ⟨x, hx, hl⟩ := exists_directionalBudget_le_expectedCost hF (bestDirectional F) z
    refine ⟨x, hx, le_antisymm ?_ hl⟩
    simpa only [hx] using bestDirectional_expectedCost_le F x
  · rintro _ ⟨x, hx, rfl⟩
    exact (bestDirectional_expectedCost_le F x).trans_eq (congrArg F.directionalBudget hx)

/-- For a binary read-once formula, one directional strategy realizes both recursive worst-case
budgets, and no directional competitor can improve either budget. The maximum of the two is
therefore the optimum without conditioning on the output. Competitors use fixed child strategies
and independent coins; arbitrary correlated mixtures of deterministic directional trees and
order-dependent child strategies are outside this class. -/
theorem exists_directional_optimal (F : PosFormula n) (hF : F.IsReadOnce) :
    ∃ s : DirectionalStrategy F,
      (∀ z, IsGreatest (s.toRandomizedTree.expectedCost '' {x | F.eval x = z})
        (F.directionalBudget z)) ∧
      ∀ (t : DirectionalStrategy F) z, ∃ x, F.eval x = z ∧
        F.directionalBudget z ≤ t.toRandomizedTree.expectedCost x :=
  ⟨bestDirectional F, bestDirectional_isGreatest F hF, exists_directionalBudget_le_expectedCost hF⟩

-- A leaf against a balanced four-leaf OR clamps the left-first probability to zero.
private example :
    let A : Bool → ℝ := fun _ => 1
    let B : Bool → ℝ := fun v => cond v (5 / 2) 4
    let p := gateOrder false A B
    (p : ℝ) = 0 ∧ gateBudget false p A B false = 4 ∧ gateBudget false p A B true = 7 / 2 := by
  norm_num [gateOrder, splitPoint, Set.coe_projIcc, gateBudget, max_def, min_def]

-- At `x₀ ∧ (x₁ ∨ x₂)`, a fair root coin would make the worst false-output cost `5 / 2`.
private example :
    let F : PosFormula 3 := .and (.var 0) (.or (.var 1) (.var 2))
    let s : DirectionalStrategy F :=
      .and ⟨1 / 5, by constructor <;> norm_num⟩ (.var 0)
        (.or ⟨1 / 2, by constructor <;> norm_num⟩ (.var 1) (.var 2))
    IsGreatest (s.toRandomizedTree.expectedCost '' {x | F.eval x = false}) (11 / 5) ∧
      IsGreatest (s.toRandomizedTree.expectedCost '' {x | F.eval x = true}) (5 / 2) := by
  let F : PosFormula 3 := .and (.var 0) (.or (.var 1) (.var 2))
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 5, by constructor <;> norm_num⟩
  let q : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  let s : DirectionalStrategy F := .and p (.var 0) (.or q (.var 1) (.var 2))
  change IsGreatest (s.toRandomizedTree.expectedCost '' {x | F.eval x = false}) (11 / 5) ∧
    IsGreatest (s.toRandomizedTree.expectedCost '' {x | F.eval x = true}) (5 / 2)
  have hp : gateOrder false (var (0 : Fin 3)).directionalBudget
      (or (var (1 : Fin 3)) (var (2 : Fin 3))).directionalBudget = p := by
    apply Subtype.ext
    norm_num [p, gateOrder, splitPoint, Set.coe_projIcc, directionalBudget_or, max_def, min_def]
  have hq : gateOrder true (var (1 : Fin 3)).directionalBudget
      (var (2 : Fin 3)).directionalBudget = q := by
    apply Subtype.ext
    norm_num [q, gateOrder, splitPoint, Set.coe_projIcc, max_def, min_def]
  have hs : bestDirectional F = s := by simp only [F, s, bestDirectional, hp, hq]
  have hF : F.IsReadOnce := by
    simp only [F, isReadOnce_and, isReadOnce_or, isReadOnce_var, leafSupport_or, leafSupport_var]
    decide
  have h₀ : F.directionalBudget false = 11 / 5 := by
    norm_num [F, directionalBudget_and, directionalBudget_or, max_def]
  have h₁ : F.directionalBudget true = 5 / 2 := by
    norm_num [F, directionalBudget_and, directionalBudget_or, max_def]
  rw [← hs, ← h₀, ← h₁]
  exact ⟨bestDirectional_isGreatest F hF false, bestDirectional_isGreatest F hF true⟩

-- A repeated variable prevents either of the single-stopping-child cases.
private example :
    let leaf : PosFormula 1 := .var 0
    let v : DirectionalStrategy leaf := .var 0
    let F := leaf.and leaf
    let p : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let s : DirectionalStrategy F := .and p v v
    F.directionalBudget false = 3 / 2 ∧
      ∀ x, F.eval x = false → s.toRandomizedTree.expectedCost x = 1 := by
  intro leaf v F p s
  constructor
  · norm_num [F, leaf, directionalBudget_and, max_def]
  · intro x hx
    have h : leaf.eval x = false := by simpa only [F, eval_and, Bool.and_self] using hx
    change (gateMix false p v.toRandomizedTree v.toRandomizedTree).expectedCost x = 1
    rw [expectedCost_gateMix false p v.computes v.computes, h]
    simp [v, p, DirectionalStrategy.expectedCost_var]

end Cslib.Circuits.Boolean.PosFormula
