/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.BPlusTree.Lookup
import CslibFrontier.DataStructure.BPlusTree.Insert
public import CslibFrontier.Languages.SQL.Query

/-!
# Indexed SQL selection on an integer column

For a query of the form `SELECT * FROM table WHERE column = key`, with an integer key and a
nullable integer column, a B+-tree can find all matching rows in one lookup. Each key's entry
holds the list of rows with that key. Building the tree from right to left preserves the
table's row order inside each entry, including repeated copies of the same row. NULL keys are
absent because SQL equality with NULL does not keep the row.

This is an original refinement between the existing B+-tree and SQL semantics. It covers a
static, in-memory index of minimum degree at least two, built from the queried table. On a column
containing only integers and NULL, the query succeeds and returns exactly the indexed rows. A value
of another type can make the SQL evaluator fail, so the refinement assumes the selected column has
integer type.

## Main definitions

* `buildIntEqIndex`: construct integer-keyed buckets that preserve table order and duplicates.

## Main results

* `buildIntEqIndex_spec`: the index is well formed and each bucket is the corresponding filter.
* `Query.eval_select_int_eq`: evaluating an integer equality selection returns exactly one bucket
  of the constructed index.
-/

public section

namespace Cslib.SQL

variable {n : ℕ}

open Cslib.DataStructure

/-- Build an index from integer keys to their rows, in the order the rows occur in the table.
Cells that are NULL or have a different type do not contribute an index entry. -/
def buildIntEqIndex (degree : ℕ) (column : Fin n) :
    List (Row n) → BPlusTree ℤ (List (Row n))
  | [] => .leaf []
  | row :: rows =>
      let index := buildIntEqIndex degree column rows
      match row column with
      | some (.int k) => BPlusTree.insert degree k (row :: (index.lookup k).getD []) index
      | _ => index

/-- For minimum degree at least two, the built index is well formed and each lookup returns
exactly the rows whose selected cell is that integer, in their original order. -/
theorem buildIntEqIndex_spec {degree : ℕ} (hDegree : 2 ≤ degree) (column : Fin n)
    (rows : List (Row n)) :
    BPlusTree.IsWF degree (buildIntEqIndex degree column rows) ∧
      ∀ key, ((buildIntEqIndex degree column rows).lookup key).getD [] =
        rows.filter (fun row => decide (row column = some (.int key))) := by
  induction rows with
  | nil =>
    exact ⟨⟨hDegree, by simp [buildIntEqIndex], fun h => absurd rfl (h []),
      by simp [buildIntEqIndex], .leaf, .leaf, by simp [buildIntEqIndex]⟩,
      fun _ => by simp [buildIntEqIndex, BPlusTree.lookup_leaf, SortedAssoc.lookupM]⟩
  | cons row rows ih =>
    rcases hCell : row column with _ | (stored | _ | _) <;>
      try solve | simp [buildIntEqIndex, hCell, ih.1, ih.2]
    refine ⟨by simpa only [buildIntEqIndex, hCell] using ih.1.insert _ _, fun key => ?_⟩
    simp only [buildIntEqIndex, hCell, BPlusTree.lookup_eq (ih.1.insert _ _),
      BPlusTree.toList_insert ih.1]
    by_cases sameKey : key = stored
    · simp [sameKey, hCell, ih.2]
    · simp [SortedAssoc.lookup_insert_of_ne sameKey, ← BPlusTree.lookup_eq ih.1,
        hCell, ih.2, Ne.symm sameKey]

private theorem evalTruth_intEquality (row : Row n) (column : Fin n) (key : ℤ) :
    (Expr.binary (.cmp .eq) (Expr.col column) (Expr.lit (.int key))).evalTruth row =
      CmpOp.eq.eval (row column) (some (.int key)) := by
  rcases h : CmpOp.eq.eval (row column) (some (.int key)) <;>
    simp [Expr.evalTruth, Expr.eval_binary, evalBinOp, h]

/-- On a nullable integer column, looking up a literal key in the built index gives exactly
the result of evaluating `SELECT * FROM table WHERE column = key`, including row order and
multiplicity. Only the chosen column needs a typing hypothesis. -/
theorem Query.eval_select_int_eq (degree : ℕ) (hDegree : 2 ≤ degree) {S : DbSchema}
    (D : Database S) (table : S.Table) (column : Fin (S.arity table)) (key : ℤ)
    (hTyped : ∀ row ∈ D table, (row column).HasType .int) :
    (Query.select (Expr.binary (.cmp .eq) (Expr.col column) (Expr.lit (.int key)))
      (.table table)).eval D =
        .ok (((buildIntEqIndex degree column (D table)).lookup key).getD []) := by
  rw [Query.eval_select, Query.eval_table, Except.ok_bind, ← Except.toOption_eq_some_iff,
    Expr.toOption_filterRows, ite_eq_left fun row hRow => by
      obtain ⟨_, hTruth⟩ :=
        CmpOp.exists_eval_eq_ok (b := some (.int key)) (op := .eq) (hTyped row hRow) rfl
      simp [evalTruth_intEquality, hTruth],
    (buildIntEqIndex_spec hDegree column (D table)).2 key]
  exact congrArg some (List.filter_congr fun _ _ => by
    simp +contextual [evalTruth_intEquality, Except.toOption_eq_some_iff,
      CmpOp.eval_eq_ok_true_iff])

end Cslib.SQL
