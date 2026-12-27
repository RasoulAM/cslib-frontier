/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Reserve
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Bounding the automatic reserve by the source

A new job contributes its own arrows and at most one previous budget per
read. If there are `m` reads, their total contribution multiplies the
previous maximum by at most `2^m`. Summing the local syntax costs and
multiplying the exponential factors bounds every declaration, irrespective
of the dependency order. There is no exponential factor for lambda depth.

## Main results

* `RoundTable.budget_le` bounds each computed budget using the declaration
  list alone.
* `RoundTable.reserve_le` bounds the capacity chosen for a compiled source.
* `Plan.reserved_rows_le` bounds the resulting table even for rejected input.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped

namespace Region

private theorem arrows_le (r : Region) : arrows r ≤ r.nodeCount := by
  induction r <;> simp only [arrows, Term.nodeCount] <;> omega

end Region

namespace RoundTable

variable {p : Plan} {n : ℕ} {e : Expr}

private theorem charge (s r m k : ℕ) :
    r + k * (s * 2 ^ m) ≤ (s + r) * 2 ^ (m + k) := by
  rw [Nat.add_mul]
  have old : k * (s * 2 ^ m) ≤ s * 2 ^ (m + k) := by
    rw [Nat.mul_comm, pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have new := Nat.mul_le_mul_left r (Nat.two_pow_pos (m + k))
  rw [Nat.mul_one] at new
  exact (Nat.add_le_add new old).trans_eq (Nat.add_comm _ _)

private theorem budgets_le (rs : List Region) :
    ∀ x ∈ budgets rs, x ≤ (rs.map Term.nodeCount).sum *
      2 ^ (rs.map fun r => r.reads.length).sum := by
  induction rs using List.reverseRecOn with
  | nil => simp [budgets, Plan.weights]
  | append_singleton rs r ih =>
    have append : budgets (rs ++ [r]) =
        budgets rs ++ [Region.arrows r + (r.reads.map (budget rs)).sum] := by
      exact Plan.weights_snoc (fun u xs => Region.arrows u + xs.sum) rs r
    simp only [append, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, List.mem_append, List.mem_singleton]
    intro x hx
    rcases hx with prev | rfl
    · exact (ih x prev).trans (Nat.mul_le_mul (Nat.le_add_right _ _)
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    · have le := List.sum_le_length_nsmul (r.reads.map (budget rs)) _ (by
        intro y hy
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
        exact List.getD_le_of_forall_le ih i)
      rw [List.length_map, smul_eq_mul] at le
      exact (Nat.add_le_add (Region.arrows_le _) le).trans (charge _ _ _ _)

theorem budget_le (rs : List Region) (i : ℕ) :
    budget rs i ≤ (rs.map Term.nodeCount).sum * 2 ^ (rs.map fun r => r.reads.length).sum :=
  List.getD_le_of_forall_le (budgets_le rs) i

theorem reserve_le (eq : plan n e = some p) :
    reserve (p.jobs n) ≤ 2 * (((3 * (n + e.lambdaDepth) + 6) * e.nodes) * 2 ^ e.nodes) := by
  apply Nat.mul_le_mul_left
  exact (List.foldr_map_max_le_iff (budget (p.jobs n))).mpr fun i _ =>
    (budget_le _ i).trans (Nat.mul_le_mul (plan_size eq).2
      (Nat.pow_le_pow_right (by decide) (plan_references eq)))

end RoundTable

theorem Plan.reserved_rows_le {p : Plan} {n : ℕ} {e : Expr} (eq : plan n e = some p) :
    p.rowCount n (RoundTable.reserve (p.jobs n)) ≤
      (1 + 2 * e.nodes * 2 ^ e.nodes) * ((3 * (n + e.lambdaDepth) + 6) * e.nodes) +
      e.nodes := by
  refine (Plan.rowCount_le eq _).trans ?_
  have slots := Nat.add_le_add_left (RoundTable.reserve_le eq) (3 * (n + e.lambdaDepth))
  refine (Nat.mul_le_mul_right e.nodes (Nat.add_le_add_right slots 7)).trans ?_
  have shift (x y : ℕ) : x + y + 7 = x + 6 + y + 1 := by omega
  rw [shift, Nat.add_mul, Nat.add_mul, Nat.add_mul 1, Nat.one_mul, Nat.one_mul]
  exact le_of_eq (by ac_rfl)

end Cslib.LambdaCalculus.HindleyMilner
