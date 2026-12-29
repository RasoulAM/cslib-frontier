/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: local-only (executable examples)

import all CslibFrontier.Databases.Relational.Yannakakis
public import CslibFrontier.Databases.Relational.GYO

/-! Concrete tree clients: both passes must remove rows, and results are checked exactly.

`import all` lets `decide` evaluate `evaluate`, `bottomUp`, `topDown` and `reduce`, whose bodies are
not exposed. -/

public section

open Cslib.Database

namespace DatabaseYannakakisTests

abbrev rootSchema : Finset Nat := {0, 1}
abbrev childSchema : Finset Nat := {1, 2}
abbrev lastSchema : Finset Nat := {2, 3}

def row (S : Finset Nat) (a b c d : Nat) : Row (fun _ : Nat => Nat) S :=
  S.restrict fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

abbrev childTree : JoinTree childSchema (childSchema ∪ lastSchema) :=
  .attach (.leaf childSchema) (.leaf lastSchema) (by decide)

abbrev chain : JoinTree rootSchema (rootSchema ∪ (childSchema ∪ lastSchema)) :=
  .attach (.leaf rootSchema) childTree (by decide)

-- The root's B=9 row has no child; the child's B=8 row has support below but no parent.
def rootRows : Table (fun _ : Nat => Nat) rootSchema :=
  {row rootSchema 10 7 0 0, row rootSchema 20 9 0 0}

def childRows : Table (fun _ : Nat => Nat) childSchema :=
  {row childSchema 0 7 30 0, row childSchema 0 8 40 0}

def lastRows : Table (fun _ : Nat => Nat) lastSchema :=
  {row lastSchema 0 0 30 100, row lastSchema 0 0 40 200}

def input : chain.Tables (fun _ => Nat) :=
  .attach (.leaf rootRows) (.attach (.leaf childRows) (.leaf lastRows))

example : input.table (.inr (.inl ())) = childRows := rfl

example : chain.root (chain.bottomUp input) = {row rootSchema 10 7 0 0} := by decide

-- Bottom-up alone leaves the unsupported B=8 branch; top-down must remove it.
example : (chain.reduce input).table (.inl ()) = {row rootSchema 10 7 0 0} ∧
    (chain.reduce input).table (.inr (.inl ())) = {row childSchema 0 7 30 0} ∧
    (chain.reduce input).table (.inr (.inr ())) = {row lastSchema 0 0 30 100} := by decide

example : chain.evaluate (chain.reduce input) =
    {row (rootSchema ∪ (childSchema ∪ lastSchema)) 10 7 30 100} := by decide

-- An empty leaf propagates through both passes to empty every occurrence.
def emptyLeafInput : chain.Tables (fun _ => Nat) :=
  .attach (.leaf rootRows) (.attach (.leaf childRows) (.leaf ∅))

example : (chain.reduce emptyLeafInput).table (.inl ()) = ∅ ∧
    (chain.reduce emptyLeafInput).table (.inr (.inl ())) = ∅ ∧
    (chain.reduce emptyLeafInput).table (.inr (.inr ())) = ∅ := by decide

example : chain.evaluate (chain.reduce emptyLeafInput) = ∅ := by decide

example : (JoinTree.leaf rootSchema).evaluate
    ((JoinTree.leaf rootSchema).reduce (.leaf rootRows)) = rootRows := by decide

abbrev leftBranch : JoinTree rootSchema (rootSchema ∪ childSchema) :=
  .attach (.leaf rootSchema) (.leaf childSchema) (by decide)

abbrev siblingSchema : Finset Nat := {1, 3}

abbrev branching : JoinTree rootSchema ((rootSchema ∪ childSchema) ∪ siblingSchema) :=
  .attach leftBranch (.leaf siblingSchema) (by decide)

-- Both siblings must use the final root table, including reductions by the other sibling.
def branchingInput : branching.Tables (fun _ => Nat) :=
  .attach (.attach (.leaf rootRows) (.leaf childRows))
    (.leaf {row siblingSchema 0 7 0 100, row siblingSchema 0 9 0 200})

example : (branching.reduce branchingInput).table (.inl (.inl ())) = {row rootSchema 10 7 0 0} ∧
    (branching.reduce branchingInput).table (.inl (.inr ())) = {row childSchema 0 7 30 0} ∧
    (branching.reduce branchingInput).table (.inr ()) = {row siblingSchema 0 7 0 100} := by decide

example : branching.evaluate (branching.reduce branchingInput) =
    {row ((rootSchema ∪ childSchema) ∪ siblingSchema) 10 7 30 100} := by decide

-- The triangle's closing attribute violates the separator condition.
example : ¬ ((rootSchema ∪ childSchema) ∩ ({0, 2} : Finset Nat) ⊆
    rootSchema ∩ {0, 2}) := by decide

-- Running intersection is needed for full reduction. On the triangle, every pair of tables is
-- consistent, so semijoins remove nothing, yet the join is empty.
def r01 : Table (fun _ : Nat => Nat) {0, 1} := {row _ 0 0 0 0, row _ 1 1 0 0}
def r12 : Table (fun _ : Nat => Nat) {1, 2} := {row _ 0 0 0 0, row _ 0 1 1 0}
def r02 : Table (fun _ : Nat => Nat) {0, 2} := {row _ 0 0 1 0, row _ 1 0 0 0}

example : semijoin r01 r12 = r01 ∧ semijoin r12 r01 = r12 ∧ semijoin r01 r02 = r01 ∧
    semijoin r02 r01 = r02 ∧ semijoin r12 r02 = r12 ∧ semijoin r02 r12 = r02 ∧
    join (join r01 r12) r02 = ∅ := by decide

-- The root stores one row but may have several distinct full extensions.
private abbrev pairTree : JoinTree ({0} : Finset ℕ) ({0} ∪ ({0, 1} : Finset ℕ)) :=
  .attach (.leaf {0}) (.leaf {0, 1}) (by decide)

private def pairInput (b : Bool) : pairTree.Tables (fun _ => Bool) :=
  .attach (.leaf {fun _ => false})
    (.leaf {fun i => if i.val = 0 then b else false, fun i => if i.val = 0 then b else true})

example : pairTree.bagCount (pairInput false) (.inl ()) (fun _ => false) = 2 := by
  exact (pairTree.bagCount_eq_card (pairInput false) (.inl ()) (fun _ => false)).trans (by decide)

-- Both input tables are nonempty but disagree on attribute zero.
example : pairTree.bagCount (pairInput true) (.inl ()) (fun _ => false) = 0 := by
  apply Nat.eq_zero_of_not_pos
  exact mt (pairTree.bagCount_pos_iff (pairInput true) (.inl ()) (fun _ => false)).mp (by decide)

end DatabaseYannakakisTests

namespace DatabaseGYOTests

open DatabaseYannakakisTests (row)

/-! ### 1. Three-relation chain `{0, 1}, {1, 2}, {2, 3}` -/

def chainBag : Fin 3 → Finset Nat
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 3}

def chainTables : (i : Fin 3) → Table (fun _ : Nat => Nat) (chainBag i)
  | 0 => {row {0, 1} 10 7 0 0, row {0, 1} 20 9 0 0}
  | 1 => {row {1, 2} 0 7 30 0, row {1, 2} 0 8 40 0}
  | 2 => {row {2, 3} 0 0 30 100, row {2, 3} 0 0 40 200}

def chainEmptyLeafTables : (i : Fin 3) → Table (fun _ : Nat => Nat) (chainBag i)
  | 0 => chainTables 0
  | 1 => chainTables 1
  | 2 => ∅

example : isAcyclicQuery chainBag = true := by decide

example : HasJoinTree chainBag := by decide

example : (buildJoinTree chainBag).isSome = true := by decide

def chainAnswer : Row (fun _ : Nat => Nat) (fullSchema chainBag) :=
  row (fullSchema chainBag) 10 7 30 100

example : evaluateAcyclic chainBag chainTables = some {chainAnswer} := by decide

example : evaluateAcyclic chainBag chainEmptyLeafTables = some ∅ := by decide

example : ∀ i : Fin 3,
    Finset.restrict₂ (π := fun _ => Nat) (subset_fullSchema chainBag i) chainAnswer ∈
      chainTables i := by
  have heval : evaluateAcyclic chainBag chainTables = some {chainAnswer} := by decide
  exact (mem_evaluateAcyclic heval chainAnswer).mp (Finset.mem_singleton_self chainAnswer)

/-! ### 2. Disjoint schemas `{0, 1}, {2, 3}` -/

def disjointBag : Fin 2 → Finset Nat
  | 0 => {0, 1}
  | 1 => {2, 3}

def disjointTables : (i : Fin 2) → Table (fun _ : Nat => Nat) (disjointBag i)
  | 0 => {row {0, 1} 1 2 0 0, row {0, 1} 3 4 0 0}
  | 1 => {row {2, 3} 0 0 5 6, row {2, 3} 0 0 7 8}

def disjointEmptyTables : (i : Fin 2) → Table (fun _ : Nat => Nat) (disjointBag i)
  | 0 => disjointTables 0
  | 1 => ∅

example : isAcyclicQuery disjointBag = true := by decide

example : HasJoinTree disjointBag := by decide

example : (buildJoinTree disjointBag).isSome = true := by decide

example : evaluateAcyclic disjointBag disjointTables =
    some {row (fullSchema disjointBag) 1 2 5 6, row (fullSchema disjointBag) 1 2 7 8,
          row (fullSchema disjointBag) 3 4 5 6, row (fullSchema disjointBag) 3 4 7 8} := by
  decide

example : evaluateAcyclic disjointBag disjointEmptyTables = some ∅ := by decide

/-! ### 3. Two distinct tables on the same schema `{0, 1}` -/

def dupBag : Fin 2 → Finset Nat
  | _ => {0, 1}

def dupTables : (i : Fin 2) → Table (fun _ : Nat => Nat) (dupBag i)
  | 0 => {row {0, 1} 1 2 0 0, row {0, 1} 3 4 0 0}
  | 1 => {row {0, 1} 3 4 0 0, row {0, 1} 5 6 0 0}

def dupDisjointTables : (i : Fin 2) → Table (fun _ : Nat => Nat) (dupBag i)
  | 0 => {row {0, 1} 1 2 0 0}
  | 1 => {row {0, 1} 5 6 0 0}

example : isAcyclicQuery dupBag = true := by decide

example : HasJoinTree dupBag := by decide

example : ∃ pres : JoinTreePresentation dupBag,
    buildJoinTree dupBag = some pres ∧ Nat.card pres.tree.Node = 2 := by
  have hsome : (buildJoinTree dupBag).isSome = true := by decide
  obtain ⟨pres, hpres⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨pres, hpres, (Nat.card_congr pres.equiv).trans (by simp)⟩

example : evaluateAcyclic dupBag dupTables =
    some {row (fullSchema dupBag) 3 4 0 0} := by decide

example : evaluateAcyclic dupBag dupDisjointTables = some ∅ := by decide

/-! ### 4. Rejected triangle `{0, 1}, {1, 2}, {0, 2}` -/

def triangleBag : Fin 3 → Finset Nat
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}

def triangleTables : (i : Fin 3) → Table (fun _ : Nat => Nat) (triangleBag i)
  | 0 => {row {0, 1} 0 0 0 0}
  | 1 => {row {1, 2} 0 0 0 0}
  | 2 => {row {0, 2} 0 0 0 0}

example : isAcyclicQuery triangleBag = false := by decide

example : (buildJoinTree triangleBag).isNone = true := by decide

example : ¬ HasJoinTree triangleBag := by decide

example : evaluateAcyclic triangleBag triangleTables = none := by decide

/-! ### 5. Empty, singleton, and non-leaf ear removal boundaries -/

def emptyBag : Fin 0 → Finset Nat := Fin.elim0

def emptyTables : (i : Fin 0) → Table (fun _ : Nat => Nat) (emptyBag i) := fun i => i.elim0

example : isAcyclicQuery emptyBag = false := by decide

example : ¬ HasJoinTree emptyBag := by decide

example : (buildJoinTree emptyBag).isNone = true := by decide

example : evaluateAcyclic emptyBag emptyTables = none := by decide

def singleBag : Fin 1 → Finset Nat := fun _ => {0, 1}

def singleTables : (i : Fin 1) → Table (fun _ : Nat => Nat) (singleBag i)
  | 0 => {row {0, 1} 10 7 0 0, row {0, 1} 20 9 0 0}

example : isAcyclicQuery singleBag = true := by decide

example : HasJoinTree singleBag := by decide

example : evaluateAcyclic singleBag singleTables =
    some {row (fullSchema singleBag) 10 7 0 0, row (fullSchema singleBag) 20 9 0 0} := by
  decide

-- Occurrence `1` is an internal (degree-2) node of the path `0 - 1 - 2` (`nonLeafTree`), yet
-- `(1, 2)` is a GYO ear and erasing `1` preserves join-tree existence.
def nonLeafEarBag : Fin 3 → Finset Nat
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {1, 2}

abbrev nonLeafTree : JoinTree ({1, 2} : Finset Nat) ((({1, 2} ∪ {0, 1}) ∪ {1, 2}) : Finset Nat) :=
  .attach (.attach (.leaf {1, 2}) (.leaf {0, 1}) (by decide)) (.leaf {1, 2}) (by decide)

example : nonLeafTree.graph.Adj (.inl (.inl ())) (.inl (.inr ())) ∧
    nonLeafTree.graph.Adj (.inl (.inl ())) (.inr ()) ∧
    IsEar Finset.univ nonLeafEarBag (1 : Fin 3) (2 : Fin 3) := by
  refine ⟨?_, ?_, by decide⟩
  · exact Or.inl (Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, Sum.inl_ne_inr⟩))
  · exact Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, Sum.inl_ne_inr⟩)

example : HasJoinTree (fun k : (Finset.univ : Finset (Fin 3)).erase 1 => nonLeafEarBag k.val) := by
  have hear : IsEar Finset.univ nonLeafEarBag (1 : Fin 3) (2 : Fin 3) := by decide
  have hall : HasJoinTree (fun k : (Finset.univ : Finset (Fin 3)) => nonLeafEarBag k.val) := by
    exact (HasJoinTree.iff_of_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) nonLeafEarBag).mpr
      (by decide)
  exact (hasJoinTree_erase_iff_of_isEar hear).mpr hall

/-! ### 6. Zero-attribute (empty) bag boundary -/

private def emptyScopeBag : Fin 3 → Finset Nat
  | 0 => {0, 1}
  | 1 => ∅
  | 2 => {1, 2}

private def emptyScopeUnitTables : (i : Fin 3) → Table (fun _ : Nat => Nat) (emptyScopeBag i)
  | 0 => {row {0, 1} 10 7 0 0, row {0, 1} 20 9 0 0}
  | 1 => {row ∅ 0 0 0 0}
  | 2 => {row {1, 2} 0 7 30 0, row {1, 2} 0 8 40 0}

private def emptyScopeZeroTables : (i : Fin 3) → Table (fun _ : Nat => Nat) (emptyScopeBag i)
  | 0 => emptyScopeUnitTables 0
  | 1 => ∅
  | 2 => emptyScopeUnitTables 2

example : isAcyclicQuery emptyScopeBag = true := by decide

example : HasJoinTree emptyScopeBag := by decide

example : (buildJoinTree emptyScopeBag).isSome = true := by decide

example : evaluateAcyclic emptyScopeBag emptyScopeUnitTables =
    some {row (fullSchema emptyScopeBag) 10 7 30 0} := by decide

example : evaluateAcyclic emptyScopeBag emptyScopeZeroTables = some ∅ := by decide

private def onlyEmptyBag : Fin 1 → Finset Nat := fun _ => ∅

example : isAcyclicQuery onlyEmptyBag = true := by decide

example : (buildJoinTree onlyEmptyBag).isSome = true := by decide

example : evaluateAcyclic onlyEmptyBag (fun _ => {row ∅ 0 0 0 0}) =
    some {row (fullSchema onlyEmptyBag) 0 0 0 0} := by decide

example : evaluateAcyclic onlyEmptyBag
    (fun _ => (∅ : Table (fun _ : Nat => Nat) ∅)) = some ∅ := by decide

end DatabaseGYOTests
