/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Retry
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PlanDepth
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ContextLayout
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.InstanceSize

/-!
# Bounding the capacity of the doubling driver by principal depth

When a declaration has a final instance of size `S`, the reachable graph
of every earlier approximation fits in `S` rows. To specialize the
earlier graph it must already be possible to realize that instance.
Bounding the size of a type tree by its depth thus bounds the number of
attempts, independently of how pessimistic the syntax-only reserve is.

## Main results

* `RoundTable.Snapshot.size_le_instance` gives a bound per definition.
* `Batch.History.attempts_le_depth` bounds the attempt count by `D+1`.
* `Batch.History.rows_le_depth` bounds the largest table from the source
  and a depth bound, whether or not the earlier attempts overflowed.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM RoundTable

variable {rule : WriteRule} {machine : ∀ n, Kernel rule n} {p : Plan}
  {n b d t : ℕ} {e : Expr} {s : Signature} {table : ℕ → Slot b}

namespace RoundTable

variable (ord : p.Ordered n 0) (snap : Snapshot (p.jobs n) Empty t table)
  {j : Fin (p.jobs n).length}
  (job : Represents Empty Unit table ((p.jobs n).get j) s)

include ord snap job in
private theorem Snapshot.admits_result {db : Results Empty}
    (solved : Plan.Each (Region.Solved db Unit) 0 (p.jobs n)) {a : Mono Empty Unit}
    (types : Region.Types db [] ((p.jobs n).get j) a) : s.Admits a :=
  (job.types a).mpr ((snap.on_plan ord solved).allows (Plan.ordered_jobs ord)
    (List.getElem?_eq_getElem j.isLt) types)

include ord snap job in
theorem Snapshot.size_le_instance {db : Results Empty}
    (solved : Plan.Each (Region.Solved db Unit) 0 (p.jobs n)) {a : Mono Empty Unit}
    (inst : Region.Instance (db j) a) : s.trim.size ≤ a.subtrees.length := by
  have exactTypes := solved _ _ (List.getElem?_eq_getElem j.isLt)
  rw [Nat.zero_add] at exactTypes
  exact (snap.admits_result ord job solved ((exactTypes a).mp inst)).size_le

include ord snap job in
theorem Snapshot.size_le_depth (small : p.principalDepth n ≤ d) :
    s.trim.size + 1 ≤ 2 ^ (d + 1) := by
  obtain ⟨_, solved, bound⟩ := Plan.principalDepth_le_iff.mp small
  have get := List.getElem?_eq_getElem j.isLt
  obtain ⟨_, types, root⟩ := (bound j).root (Plan.ordered_jobs ord _ _ get)
  have admits := snap.admits_result ord job solved types
  exact admits.size_le_depth.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ root))

include ord in
theorem Concludes.capacity_lt {last : Fin (p.jobs n).length}
    (full : Concludes (p.jobs n) Empty Unit b last .exhausted)
    (small : p.principalDepth n ≤ d) : b + 1 < 2 ^ (d + 1) - 1 := by
  cases full with
  | exhausted snap _ j _ exactTypes large =>
    have := snap.size_le_depth ord exactTypes small
    omega

end RoundTable

namespace Batch.History

variable {res : Retry} (ord : p.Ordered n 0)
  (h : History machine n p 0 res) (small : p.principalDepth n ≤ d)

include ord h small in
theorem attempts_le_depth : res.last + 1 ≤ d + 1 := by
  cases hlast : res.last with
  | zero => omega
  | succ i =>
    obtain ⟨_, ran, full⟩ := h.before (Nat.zero_le i) (by omega)
    have why := concludes ord (Inspection.ran ran) Empty Unit
    rw [full] at why
    have lt := why.capacity_lt ord small
    rw [slot_size] at lt
    by_contra! big
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show d + 1 ≤ i + 1 by omega)
    exact (Nat.not_lt.mpr ((Nat.sub_le _ _).trans le)) lt

include h small in
theorem rows_le_depth (eq : plan n e = some p) :
    p.rowCount n (capacity res.last) ≤
      (3 * (n + e.lambdaDepth) + 2 ^ (d + 1) + 6) * e.nodes := by
  apply (Plan.rowCount_le eq _).trans
  apply Nat.mul_le_mul_right
  have lt := Nat.pow_le_pow_right (by decide : 0 < 2)
    (h.attempts_le_depth (plan_ordered eq) small)
  rw [← slot_size] at lt
  omega

end Batch.History

end Cslib.LambdaCalculus.HindleyMilner
