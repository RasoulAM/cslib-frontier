/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Snapshot
import CslibFrontier.Foundations.Data.List.FoldMax
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# An a priori slot bound, including ill-typed terms

The safety bound comes entirely from syntax. Start with one constructor
per application and abstraction, count each read of a prior signature
separately, and take the maximum only over definitions whose signatures
are read. This computes on the list of jobs without constructing an
expanded term. It can be pessimistic when many equations collapse.

## Main results

* `RoundTable.Snapshot.count_le` controls every intermediate approximation.
* `RoundTable.Concludes.not_exhausted` rules out exhaustion even on the way
  to a type error.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

namespace RoundTable

universe u v

/-- Calculate the bounds once, before looking up the suppliers of each use. -/
@[expose] def budgets (rs : List Region) :=
  Plan.weights (fun r pred => Region.arrows r + pred.sum) rs

/-- Upper bound on the number of arrow descriptors published by a job.
Shared definitions are weighted by the number of uses, including the
mandatory check at each binding. -/
@[expose] def budget (rs : List Region) (i : ℕ) := (budgets rs).getD i 0

/-- A sufficient number of positions in addition to the root word.
Only signatures that actually supply some reference need slots. -/
@[expose] def reserve (rs : List Region) :=
  let values := budgets rs
  2 * (((rs.flatMap Region.reads).map (fun i => values.getD i 0)).foldr max 0)

variable {rs : List Region} {i b t : ℕ} {r : Region} {table : ℕ → Slot b}
  {Base : Type u} {X : Type v} {last : Fin rs.length} {v : Verdict}
  (ord : Plan.Each (Region.Scoped 0) 0 rs)

theorem budget_eq (get : rs[i]? = some r) (earlier : ∀ j ∈ r.reads, j < i) :
    budget rs i = arrowCost (budget rs) r := by
  refine (Plan.weight_eq (fun r pred => Region.arrows r + pred.sum) get).trans ?_
  have same : (r.reads.map fun j => if j < i then budget rs j else 0) =
      r.reads.map (budget rs) := List.map_congr_left fun j hj => ite_eq_left (earlier j hj)
  exact congrArg (fun xs : List ℕ => Region.arrows r + xs.sum) same

private theorem demanded_le (h : Demanded rs i) : 2 * budget rs i ≤ reserve rs := by
  obtain ⟨j, used⟩ := h
  exact Nat.mul_le_mul_left 2 ((List.foldr_map_max_le_iff _).mp le_rfl i
    (List.mem_flatMap.mpr ⟨rs.get j, List.get_mem _ _, used⟩))

include ord in
private theorem cost_le
    (small : ∀ i, Demanded rs i → (table i).edges.count ≤ budget rs i)
    (j : Fin rs.length) :
    arrowCost (fun i => (table i).edges.count) (rs.get j) ≤ budget rs j := by
  have get : rs[j.val]? = some (rs.get j) := List.getElem?_eq_getElem j.isLt
  have scopeOK : Region.Scoped 0 j.val (rs.get j) := by simpa using ord j _ get
  rw [budget_eq get scopeOK.read_lt]
  exact Nat.add_le_add_left (List.sum_le_sum (fun i hi => small i ⟨j, hi⟩)) _

include ord in
theorem Snapshot.count_le (snap : Snapshot rs Base t table) :
    ∀ i, Demanded rs i → (table i).edges.count ≤ budget rs i := by
  induction snap with
  | initial => intro i _; rw [Slot.blank_count]; exact Nat.zero_le _
  | update prev v res out fits ih =>
    rename_i answers
    intro i used
    obtain ⟨k, read⟩ := used
    have scopeOK : Region.Scoped 0 k.val (rs.get k) := by
      simpa using ord k.val _ (List.getElem?_eq_getElem k.isLt)
    have hi : i < rs.length := (scopeOK.read_lt i read).trans k.isLt
    let j : Fin rs.length := ⟨i, hi⟩
    rw [savedTable_get fits j ⟨k, read⟩, Slot.save_count]
    exact (v.result_count res j (out j)).trans (cost_le ord ih j)

include ord in
private theorem Snapshot.fits (snap : Snapshot rs Base t table)
    {s : Signature} (j : Fin rs.length) (use : Demanded rs j)
    (job : Represents Base X table (rs.get j) s) : s.trim.size ≤ reserve rs + 1 := by
  have arrows := job.count.trans (cost_le ord (snap.count_le ord) j)
  exact s.trim_le_arrows.trans
    (Nat.succ_le_succ ((Nat.mul_le_mul_left 2 arrows).trans (demanded_le use)))

include ord in
theorem Concludes.not_exhausted (result : Concludes rs Base X b last v)
    (space : reserve rs ≤ b) : v ≠ .exhausted := by
  rintro rfl
  cases result with
  | exhausted snap _ j use job large =>
    exact Nat.not_lt_of_ge ((snap.fits ord j use job).trans (Nat.succ_le_succ space)) large

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
