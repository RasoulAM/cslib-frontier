/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.ConstructorRows
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RoundTable
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting the arrow equations of one job

An abstraction or application introduces one arrow, and a variable
introduces none. Each reference adds the constructors of a separate
copy of its current signature. Counting equations rather than total rows
keeps slot padding out of the recurrence.

## Main results

* `Pool.Layout.constructors` counts the term and descriptor contributions.
* `RoundTable.Valid.result_count` bounds a jointly inferred signature by the
  two contributions of its own job.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped PRAM IndexedTypeGraph ScopedRow

variable {n M w waves b : ℕ} {Base : Type*} {rows : Fin n → ScopedRow n}
  {layout : InferenceLayout n M} {mem : Memory M w}

/-- Number of arrow constraints introduced by a let-free syntax tree. -/
@[expose] def Region.arrows {V : Type*} : Term V → ℕ
  | .fvar _ | .bvar _ => 0
  | .abs body => Region.arrows body + 1
  | .app f x => Region.arrows f + Region.arrows x + 1

private theorem Region.arrows_term (r : Region) (i j : ℕ) :
    arrows (term i j r) = arrows r := by
  induction r generalizing i j <;> simp [term, arrows, *]

private theorem sum_rows (rows : Fin n → ScopedRow n) :
    (constructorRows rows).card =
      ((List.finRange n).map fun i => (constructorRow (rows i)).toNat).sum := by
  rw [constructorRows, Finset.card_filter, ← List.ofFn_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  cases constructorRow (rows i) <;> rfl

private theorem source_arrows {t : Term Empty} {scope : List (Fin n)} {root : Fin n}
    (src : ResolvedLayout rows scope root t) :
    (src.preorder.map fun i => (constructorRow (rows i)).toNat).sum = Region.arrows t := by
  induction src with
  | bound _ eq => simp [ResolvedLayout.preorder, eq, constructorRow, Region.arrows]
  | abs eq _ ih =>
    rw [ResolvedLayout.preorder, List.map_cons, List.sum_cons, eq, ih, Region.arrows,
      Nat.add_comm]
    rfl
  | app eq _ _ left right =>
    rw [ResolvedLayout.preorder, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, eq, left, right, Region.arrows, Nat.add_comm]
    rfl

theorem Pool.Layout.constructors {p : Pool} {t : Term Empty}
    {data : ResolvedLayout.Input (p.size + t.nodeCount)}
    (lay : p.Layout t data) :
    (constructorRows data.rows).card = Region.arrows t + p.edges.count := by
  rw [sum_rows, ← (lay.order.map _).sum_eq, List.map_append, List.sum_append, source_arrows,
    List.map_map, ← List.ofFn_eq_map, List.sum_ofFn, Arrows.count_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, lay.graph, Arrows.row]
  cases p.edges i with
  | none => rfl
  | some pair => cases pair; rfl

private theorem Pool.uniform_count {m : ℕ} (root : Fin m → Fin n) (edges : Fin m → Arrows n) :
    (uniform root edges).edges.count = ∑ j, (edges j).count := by
  rw [Arrows.count_eq]
  change (∑ i : Fin (m * n), ((uniform root edges).edges i).isSome.toNat) = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Arrows.count_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [uniform_edges, Option.isSome_map]

namespace RoundTable

variable {rs : List Region} {r : Region} {table : ℕ → Slot b}

/-- Contribution of syntax and one copy of each dependency per occurrence. -/
@[expose] def arrowCost (count : ℕ → ℕ) (r : Region) :=
  Region.arrows r + (r.reads.map count).sum

private theorem Local.constructors (job : Local table r) :
    (constructorRows job.data.rows).card = arrowCost (fun i => (table i).edges.count) r := by
  refine job.layout.constructors.trans ?_
  rw [Region.arrows_term, inputs_eq, Pool.uniform_count, arrowCost]
  rw [← List.sum_ofFn]
  conv_rhs => rw [← List.ofFn_get r.reads, List.map_ofFn]
  rfl

theorem Valid.result_count (v : Valid rs table rows)
    (res : InferenceResult layout Base rows mem waves)
    (j : Fin rs.length) {s : Signature} (read : output layout mem (v.result j) = some s) :
    s.trim.edges.count ≤ arrowCost (fun i => (table i).edges.count) (rs.get j) := by
  rw [← (v.job j).constructors]
  exact v.placed.arrow_bound res j (v.job j).data.root read

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
