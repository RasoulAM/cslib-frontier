/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.FractionalBlockSensitivity
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.NormNum

/-!
# Fractional block sensitivity bounds expected query cost

Fix an input `x` and a fractional packing of the sensitive blocks of `f` there. For each
sampled tree, the queries it makes on `x` certify its own output. Thus the total packing weight
of blocks whose flips change that output is at most the number of queries. On any remaining
sensitive block, the tree must err on `x` or on the flipped input. This is the missed-block
argument of `Randomized.Nisan`, with packing weights replacing the count of disjoint blocks.

Averaging and taking the supremum over packings gives the inputwise bound below. The exact
factor and expected-cost statement are proved by this direct argument. Kulkarni and Tal
[KulkarniTal2016, §1, pp. 2–3] describe the measure and relate it to bounded-error query
complexity via randomized certificate complexity.

## Main results

* `Cslib.RandomizedDecisionTree.Computes.scaled_fractionalBlockSensitivityAt_le_expectedCost`:
  if a randomized decision tree has error at most `ε` on every input, the expected number of
  queries it executes on `x` is at least `(1 - 2ε) fbs_x(f)`.

## References

* [R. Kulkarni and A. Tal, *On Fractional Block Sensitivity*][KulkarniTal2016]
-/

public section

open scoped BigOperators

namespace Cslib.RandomizedDecisionTree

open BitString QueryComplexity

variable {n : ℕ} {f : BooleanFunction n} {x : BitString n}
  {w : Block n → ℝ} {μ : RandomizedDecisionTree (Fin n) Bool} {ε : ℝ}

private theorem sum_distinguished_le_cost (hw : IsFractionalBlockPacking f x w)
    (t : DecisionTree (Fin n) Bool) :
    ∑ B, (if IsSensitiveBlock t.eval x B then w B else 0) ≤ t.cost x := by
  let v : Block n → ℝ := fun B => if IsSensitiveBlock t.eval x B then w B else 0
  have hv : IsFractionalBlockPacking t.eval x v := by
    refine ⟨fun B => ite_nonneg (hw.1 B) le_rfl, fun B hB => ite_eq_right hB, fun i => ?_⟩
    refine (Finset.sum_le_sum fun B _ => ?_).trans (hw.2.2 i)
    change (if IsSensitiveBlock t.eval x B then w B else 0) ≤ w B
    split_ifs
    · exact le_rfl
    · exact hw.1 B
  exact (sum_le_card_of_isCertificate hv (fun _ hy => t.eval_eq_of_forall_mem_queries hy)).trans
    (Nat.cast_le.2 (t.card_queries_le_cost x))

private def errorIndicator (f : BooleanFunction n) (t : DecisionTree (Fin n) Bool)
    (y : BitString n) : ℝ :=
  if t.eval y = f y then 0 else 1

private theorem errorIndicator_nonneg (t : DecisionTree (Fin n) Bool) (y : BitString n) :
    0 ≤ errorIndicator f t y :=
  ite_nonneg le_rfl zero_le_one

private theorem sum_packing_le_cost_add_errors (hw : IsFractionalBlockPacking f x w)
    (t : DecisionTree (Fin n) Bool) :
    ∑ B, w B ≤ (t.cost x : ℝ) +
      ∑ B, w B * (errorIndicator f t x + errorIndicator f t (flipBlock B x)) := by
  refine le_trans ?_ (add_le_add (sum_distinguished_le_cost hw t) le_rfl)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun B _ => ?_
  by_cases hB : IsSensitiveBlock f x B
  · by_cases ht : IsSensitiveBlock t.eval x B
    · rw [ite_eq_left ht]
      exact le_add_of_nonneg_right
        (mul_nonneg (hw.1 B) (add_nonneg (errorIndicator_nonneg t x) (errorIndicator_nonneg t _)))
    · simp only [ite_eq_right ht, zero_add]
      refine le_mul_of_one_le_right (hw.1 B) ?_
      have hsame : t.eval (flipBlock B x) = t.eval x := not_not.mp ht
      by_cases hx : t.eval x = f x
      · have hy : t.eval (flipBlock B x) ≠ f (flipBlock B x) :=
          fun hy => hB (hy.symm.trans (hsame.trans hx))
        simp [errorIndicator, hx, hy]
      · simpa only [errorIndicator, ite_eq_right hx] using
          le_add_of_nonneg_right (a := (1 : ℝ)) (errorIndicator_nonneg (f := f) t (flipBlock B x))
  · simp [hw.2.1 B hB]

private theorem scaled_packing_le_expectedCost (h : μ.Computes ε f)
    (hw : IsFractionalBlockPacking f x w) :
    (1 - 2 * ε) * (∑ B, w B) ≤ μ.expectedCost x := by
  have htotal : ∑ t ∈ μ.weights.support, μ.weights t = 1 := by
    simpa only [Finsupp.sum] using μ.total
  have havg := Finset.sum_le_sum fun t (_ : t ∈ μ.weights.support) =>
    mul_le_mul_of_nonneg_left (sum_packing_le_cost_add_errors hw t) (μ.weights_nonneg t)
  rw [← Finset.sum_mul, htotal, one_mul] at havg
  have hsplit : ∑ t ∈ μ.weights.support, μ.weights t *
      ((t.cost x : ℝ) + ∑ B, w B * (errorIndicator f t x +
        errorIndicator f t (flipBlock B x))) =
      μ.expectedCost x + ∑ B, w B * (μ.errorProb f x + μ.errorProb f (flipBlock B x)) := by
    sum_ring [mul_add, expectedCost_eq_sum, errorProb_eq_sum, Finsupp.sum, errorIndicator]
  have herr : ∑ B, w B * (μ.errorProb f x + μ.errorProb f (flipBlock B x)) ≤
      2 * ε * (∑ B, w B) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun B _ => ?_
    rw [mul_comm (2 * ε)]
    exact mul_le_mul_of_nonneg_left ((add_le_add (h x) (h (flipBlock B x))).trans_eq
      (two_mul ε).symm) (hw.1 B)
  rw [sub_mul, one_mul, sub_le_iff_le_add]
  exact (havg.trans_eq hsplit).trans (add_le_add le_rfl herr)

/-- **Inputwise expected query lower bound:** for a randomized decision tree computing a total
Boolean function `f` with two-sided error at most `ε` on every input, the expected number of
queries it executes on `x` is at least `(1 - 2ε) fbs_x(f)`. This is a direct argument using the
fractional packing measure described in [KulkarniTal2016, §1, pp. 2–3], not a source theorem.
For `ε ≥ 1/2` the bound is trivial. -/
theorem Computes.scaled_fractionalBlockSensitivityAt_le_expectedCost (h : μ.Computes ε f)
    (x : BitString n) :
    (1 - 2 * ε) * fractionalBlockSensitivityAt f x ≤ μ.expectedCost x := by
  by_cases hc : 0 < 1 - 2 * ε
  · rw [mul_comm, ← le_div_iff₀ hc]
    refine fractionalBlockSensitivityAt_le fun w hw => (le_div_iff₀ hc).2 ?_
    rw [mul_comm]
    exact scaled_packing_le_expectedCost h hw
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc)
      (fractionalBlockSensitivityAt_nonneg f x)).trans expectedCost_nonneg

/-- Sharpness at positive error: read the single bit with probability `1/2`, and otherwise
guess it with a fair coin. With error at most `1/4`, the expected cost on the false input
attains the lower bound of `1/2`. -/
private example :
    ∃ μ : RandomizedDecisionTree (Fin 1) Bool,
      μ.Computes (1 / 4) (fun x => x 0) ∧
      (1 - 2 * (1 / 4)) * fractionalBlockSensitivityAt (fun x : BitString 1 => x 0)
        (fun _ => false) = μ.expectedCost (fun _ => false) ∧
      μ.expectedCost (fun _ => false) = 1 / 2 := by
  let g (c : Fin 4) : DecisionTree (Fin 1) Bool :=
    if c = 0 then .leaf false else if c = 1 then .leaf true else .node 0 (.leaf false) (.leaf true)
  have hμ : (uniformMixture g).Computes (1 / 4) (fun x => x 0) := by
    intro x
    rw [errorProb_uniformMixture, ← Finset.sum_boole, Fintype.card_fin, Fin.sum_univ_four]
    cases hx : x 0 <;> norm_num [g, hx]
  have hcost : (uniformMixture g).expectedCost (fun _ => false) ≤ 1 / 2 := by
    rw [expectedCost_uniformMixture, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      Fin.sum_univ_four]
    norm_num [g]
  have hfbs : (1 : ℝ) ≤ fractionalBlockSensitivityAt (fun x : BitString 1 => x 0)
      (fun _ => false) := by
    refine one_le_fractionalBlockSensitivityAt (B := {0}) ?_
    simp [IsSensitiveBlock]
  have hscaled : (1 / 2 : ℝ) ≤
      (1 - 2 * (1 / 4)) * fractionalBlockSensitivityAt (fun x : BitString 1 => x 0)
        (fun _ => false) := calc
    (1 / 2 : ℝ) = (1 - 2 * (1 / 4)) * 1 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hfbs (by norm_num)
  have hbound := hμ.scaled_fractionalBlockSensitivityAt_le_expectedCost (fun _ => false)
  exact ⟨uniformMixture g, hμ, le_antisymm hbound (hcost.trans hscaled),
    le_antisymm hcost (hscaled.trans hbound)⟩

end Cslib.RandomizedDecisionTree
