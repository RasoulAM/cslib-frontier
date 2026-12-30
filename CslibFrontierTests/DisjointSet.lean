/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.DataStructure.DisjointSet.UnionFind
public import CslibFrontier.DataStructure.DisjointSet.RollbackUnionFind
public import CslibFrontier.Algorithms.Lean.DynamicConnectivity.Offline

/-!
# Worked disjoint-set and union-find examples

These kernel-checked examples (using no `native_decide`) exercise:

1. Empty (`n = 0`) and singleton (`n = 1`) boundary cases.
2. Tightness of the logarithmic rank and traversal bounds (`uf.rank r = Nat.log 2 4 = 2` and
   `findSteps uf 0 = Nat.log 2 4 + 1 = 3` on a balanced 4-element merge sequence), together with
   observable step reduction from path compression on repeated `Op.same` queries.
3. Adaptive cycle filtering and component conservation via `spanningForestEdges` on a 6-vertex
   disconnected multigraph with redundant cycle edges.
4. Necessity of `ValidRank`: a legal `Batteries.UnionFind` chain of length `4` with artificial
   ranks `0, 1, 2, 3` violates `ValidRank` and exceeds both `Nat.log 2 4` and
   `Nat.log 2 4 + 1`.
-/

public section

namespace CslibFrontierTests.DisjointSet

open Cslib.DataStructure.DisjointSet
open Cslib.DataStructure.DisjointSet.UnionFind
open Cslib.DataStructure

-- Empty and singleton universes are total and preserve component counts.
example :
    (init 0).numComp = 0 ∧
      (Partition.discrete 0).numComponents = 0 ∧
      (run (init 0) getNumComponents).value = 0 ∧
      (run (init 0) getNumComponents).traces = [1] ∧
      (run (init 1) (union 0 0)).value = false ∧
      (run (init 1) (union 0 0)).state.numComp = 1 ∧
      (run (init 1) (union 0 0)).traces = [3] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Build a balanced 4-element tree:
-- `union 0 1` links 0 -> 1 (rank 1), `union 2 3` links 2 -> 3 (rank 1),
-- and `union 1 3` links 1 -> 3 (rank 2), creating the 2-edge path 0 -> 1 -> 3.
def buildFourChain : (spec 4).Client (Bool × Bool × Bool) := do
  let m₁ ← union 0 1
  let m₂ ← union 2 3
  let m₃ ← union 1 3
  pure (m₁, m₂, m₃)

def stateFourChain : State 4 :=
  (run (init 4) buildFourChain).state

theorem validRank_stateFourChain : ValidRank stateFourChain.uf :=
  (run_correct buildFourChain (rep_init 4)).2.1.validRank

-- All three unions merge distinct components, reaching 1 component with root 3 of rank 2 = log₂ 4
-- and `findSteps` from leaf 0 equal to 3 = log₂ 4 + 1 (tightness of `findSteps_le_log_add_one`).
example :
    ValidRank stateFourChain.uf ∧
      (run (init 4) buildFourChain).value = (true, true, true) ∧
      stateFourChain.numComp = 1 ∧
      stateFourChain.uf.rank 3 = 2 ∧
      Nat.log 2 stateFourChain.uf.size = 2 ∧
      findSteps stateFourChain.uf ⟨0, by decide⟩ = 3 ∧
      Nat.log 2 stateFourChain.uf.size + 1 = 3 :=
  ⟨validRank_stateFourChain, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Executable `CompressResult` check across the `module` boundary: compressing leaf `0` in
-- `stateFourChain` (`0 -> 1 -> 3`) returns root `3`, inspects `3` nodes, redirects `0` to `3` in
-- `.forest`, and lowers a repeat compression's `.steps` to `2` (while the root `3` takes `1` step).
example :
    let c₁ : CompressResult stateFourChain.uf.size :=
      compressWithSteps stateFourChain.uf ⟨0, by decide⟩
    let c₂ : CompressResult c₁.forest.size := compressWithSteps c₁.forest ⟨0, by decide⟩
    let cRoot : CompressResult stateFourChain.uf.size :=
      compressWithSteps stateFourChain.uf ⟨3, by decide⟩
    c₁.root = ⟨3, by decide⟩ ∧ c₁.steps = 3 ∧ c₁.forest.parent 0 = 3 ∧
      c₁.forest.parent 1 = 3 ∧ c₁.forest.rank 3 = 2 ∧ c₁.forest.size = 4 ∧
      c₂.root = ⟨3, by decide⟩ ∧ c₂.steps = 2 ∧ c₂.forest.parent 0 = 3 ∧
      cRoot.root = ⟨3, by decide⟩ ∧ cRoot.steps = 1 := by
  decide

-- Querying `same 0 3` twice in succession compresses `0 -> 1 -> 3` to `0 -> 3`:
-- the first query inspects 3 + 1 = 4 nodes, and the second inspects 2 + 1 = 3 nodes.
private def querySameTwice : (spec 4).Client (Bool × Bool × Bool) := do
  let q₁ ← same 0 3
  let q₂ ← same 0 3
  let redundant ← union 0 2
  pure (q₁, q₂, redundant)

example :
    (run stateFourChain querySameTwice).value = (true, true, false) ∧
      (run stateFourChain querySameTwice).traces = [4, 3, 5] ∧
      (run stateFourChain querySameTwice).state.numComp = 1 :=
  ⟨rfl, rfl, rfl⟩

-- Adaptive spanning-forest client on a 6-vertex graph with two cycle-closing edges `(0, 2)` and
-- `(4, 3)` and isolated vertex `5`.
private def sampleGraph : List (Fin 6 × Fin 6) :=
  [(0, 1), (1, 2), (0, 2), (3, 4), (4, 3)]

private def forestAndComponents :
    (spec 6).Client (List (Fin 6 × Fin 6) × ℕ × Bool × Bool) := do
  let forest ← spanningForestEdges id sampleGraph
  let comps ← getNumComponents
  let c₀₂ ← same 0 2
  let c₀₃ ← same 0 3
  pure (forest, comps, c₀₂, c₀₃)

example :
    (run (init 6) forestAndComponents).value = ([(0, 1), (1, 2), (3, 4)], 3, true, false) ∧
      (run (init 6) forestAndComponents).value =
        (spec 6).clientResult (Partition.discrete 6) forestAndComponents ∧
      total id (run (init 6) forestAndComponents).traces ≤
        (spec 6).totalCost (charge 6) (Partition.discrete 6)
          ((spec 6).clientHistory (Partition.discrete 6) forestAndComponents) ∧
      total id (run (init 6) (spanningForestEdges id sampleGraph)).traces ≤
        sampleGraph.length * (2 * Nat.log 2 6 + 3) ∧
      (eval (spec 6) (spanningForestEdges id sampleGraph) (Partition.discrete 6)).2.numComponents +
        (eval (spec 6) (spanningForestEdges id sampleGraph)
          (Partition.discrete 6)).1.length = 6 := by
  refine ⟨rfl,
    (run_correct forestAndComponents (rep_init 6)).1,
    (run_correct forestAndComponents (rep_init 6)).2.2.1, ?_, ?_⟩
  · rw [← runClient_spanningForestEdges_length id sampleGraph (Partition.discrete 6)]
    exact (run_correct (spanningForestEdges id sampleGraph) (rep_init 6)).2.2.2
  · simpa using spanningForestEdges_numComponents_add_length id sampleGraph (Partition.discrete 6)

-- History-adaptive `connectIfNew`: after `spanningForestEdges id sampleGraph`, `(0, 2)` is already
-- connected (issuing 1 operation `[Op.same 0 2]`), whereas `(0, 3)` bridges two components
-- (issuing 2 operations `[Op.same 0 3, Op.union 0 3]`).
example :
    let p := (eval (spec 6) (spanningForestEdges id sampleGraph) (Partition.discrete 6)).2
    (spec 6).clientResult p (connectIfNew 0 2) = false ∧
      (spec 6).clientHistory p (connectIfNew 0 2) = [.same 0 2] ∧
      (spec 6).clientResult p (connectIfNew 0 3) = true ∧
      (spec 6).clientHistory p (connectIfNew 0 3) = [.same 0 3, .union 0 3] :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Existence form of `realized_client` instantiated at `rep_init`.
example :
    ∃ s' traces,
      Executes (Exec 6) (spanningForestEdges id sampleGraph) (init 6)
        ((spec 6).clientResult (Partition.discrete 6) (spanningForestEdges id sampleGraph))
        s' traces ∧
      Rep ((spec 6).clientState (Partition.discrete 6) (spanningForestEdges id sampleGraph)) s' ∧
      total id traces ≤
        (spec 6).totalCost (charge 6) (Partition.discrete 6)
          ((spec 6).clientHistory (Partition.discrete 6) (spanningForestEdges id sampleGraph)) :=
  realized_client (spanningForestEdges id sampleGraph) (rep_init 6)

-- Necessity of `ValidRank`: a 4-node chain `0 -> 1 -> 2 -> 3` with artificial ranks `0, 1, 2, 3`
-- satisfies `Batteries.UnionFind`'s structural invariants (`parentD_lt` and `rankD_lt`), yet
-- violates `ValidRank` and exceeds both `Nat.log 2 4 = 2` and `Nat.log 2 4 + 1 = 3`.
private def unrankedChain : Batteries.UnionFind where
  arr := #[⟨1, 0⟩, ⟨2, 1⟩, ⟨3, 2⟩, ⟨3, 3⟩]
  parentD_lt {i} hi := by
    decide +revert
  rankD_lt {i} hne := by
    by_cases hi : i < 4
    · match i, hi with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => exact absurd rfl hne
    · exfalso
      exact hne (Batteries.UnionFind.parentD_of_not_lt hi)

example :
    unrankedChain.size = 4 ∧
      unrankedChain.rank 3 = 3 ∧
      Nat.log 2 unrankedChain.size = 2 ∧
      findSteps unrankedChain ⟨0, by decide⟩ = 4 ∧
      ¬ ValidRank unrankedChain := by
  refine ⟨rfl, rfl, rfl, rfl, fun hvalid => ?_⟩
  have hlog := hvalid.rank_le_log 3
  have hrk : unrankedChain.rank 3 = 3 := rfl
  have hsz : Nat.log 2 unrankedChain.size = 2 := rfl
  omega

section RollbackUnionFindTests

open Cslib.DataStructure.DisjointSet.RollbackUnionFind

-- Empty (`n = 0`) and singleton (`n = 1`) rollback boundary cases.
example :
    (RollbackUnionFind.init 0).numComp = 0 ∧
      (RollbackUnionFind.init 0).mark = 0 ∧
      (rollbackTo (RollbackUnionFind.init 0) 0).state = RollbackUnionFind.init 0 ∧
      (rollbackTo (RollbackUnionFind.init 0) 0).undos = 0 ∧
      (rollbackTo (RollbackUnionFind.init 0) 5).state = RollbackUnionFind.init 0 ∧
      (applyEdges (RollbackUnionFind.init 0) []).state = RollbackUnionFind.init 0 ∧
      (applyEdges (RollbackUnionFind.init 0) []).parentInspections = 0 ∧
      (RollbackUnionFind.union (RollbackUnionFind.init 1) 0 0).merged = false ∧
      (RollbackUnionFind.union (RollbackUnionFind.init 1) 0 0).state = RollbackUnionFind.init 1 ∧
      (RollbackUnionFind.union (RollbackUnionFind.init 1) 0 0).steps = 2 ∧
      (RollbackUnionFind.same (RollbackUnionFind.init 1) 0 0).answer = true ∧
      (RollbackUnionFind.same (RollbackUnionFind.init 1) 0 0).steps = 2 ∧
      (rollbackTo (RollbackUnionFind.init 1) 0).undos = 0 := by
  decide

-- Mixed effective unions, redundant unions, and self-loops rolled back to a saved mark restore
-- the exact `State` (all parents, ranks, component count, and undo history) with `undos <= len`.
example :
    let s₁ := (applyEdges (RollbackUnionFind.init 5) [(0, 1)]).state
    let es : List (Fin 5 × Fin 5) := [(1, 2), (0, 2), (2, 2), (3, 4), (4, 3), (0, 0)]
    let app := applyEdges s₁ es
    let rb := rollbackTo app.state s₁.mark
    s₁.mark = 1 ∧
      app.state.mark = 3 ∧
      app.state.numComp = 2 ∧
      (RollbackUnionFind.same app.state 0 2).answer = true ∧
      (RollbackUnionFind.same app.state 3 4).answer = true ∧
      (RollbackUnionFind.same app.state 0 3).answer = false ∧
      rb.undos = 2 ∧
      rb.undos ≤ es.length ∧
      rb.state = s₁ ∧
      (∀ i : Fin 5, rb.state.parent i.val = s₁.parent i.val) ∧
      (∀ i : Fin 5, rb.state.rank i.val = s₁.rank i.val) ∧
      rb.state.numComp = s₁.numComp ∧
      rb.state.history = s₁.history := by
  decide

-- Two distinct branches starting from the same saved mark `m`: Branch A merges `(0, 2)` along
-- with redundant `(0, 1)` and self-loop `(2, 2)`, then rolls back to `m`; Branch B starts from
-- the restored state, merges `(1, 3)` while verifying `(0, 2)` is disconnected, and rolls back.
example :
    let sBase := (applyEdges (RollbackUnionFind.init 4) [(0, 1)]).state
    let m := sBase.mark
    let sA := (applyEdges sBase [(0, 2), (0, 1), (2, 2)]).state
    let rbA := rollbackTo sA m
    let sB := (applyEdges rbA.state [(1, 3)]).state
    let rbB := rollbackTo sB m
    m = 1 ∧
      sA.mark = 2 ∧
      sA.numComp = 2 ∧
      (RollbackUnionFind.same sA 0 2).answer = true ∧
      (RollbackUnionFind.same sA 1 3).answer = false ∧
      rbA.undos = 1 ∧
      rbA.state = sBase ∧
      sB.mark = 2 ∧
      sB.numComp = 2 ∧
      (RollbackUnionFind.same sB 0 2).answer = false ∧
      (RollbackUnionFind.same sB 1 3).answer = true ∧
      (RollbackUnionFind.same sB 0 3).answer = true ∧
      rbB.undos = 1 ∧
      rbB.state = sBase := by
  decide

-- Balanced 4-element tree (`0 -> 1 -> 3`, `2 -> 3`) built via `RollbackUnionFind`: `findRoot`
-- achieves the tight `Nat.log 2 4 + 1 = 3` inspection bound, and repeated `same` queries do not
-- compress `parent 0` so both queries inspect `3 + 1 = 4` nodes.
private def rollbackFourChain : RollbackUnionFind.State 4 :=
  (applyEdges (RollbackUnionFind.init 4) [(0, 1), (2, 3), (1, 3)]).state

example :
    rollbackFourChain.numComp = 1 ∧
      rollbackFourChain.mark = 3 ∧
      rollbackFourChain.parent 0 = 1 ∧
      rollbackFourChain.parent 1 = 3 ∧
      rollbackFourChain.parent 2 = 3 ∧
      rollbackFourChain.parent 3 = 3 ∧
      rollbackFourChain.rank 3 = 2 ∧
      (findRoot rollbackFourChain 0).root = 3 ∧
      (findRoot rollbackFourChain 0).steps = 3 ∧
      (findRoot rollbackFourChain 0).steps = Nat.log 2 4 + 1 ∧
      (RollbackUnionFind.same rollbackFourChain 0 3).answer = true ∧
      (RollbackUnionFind.same rollbackFourChain 0 3).steps = 4 := by
  decide

-- Concrete witness that path compression breaks root-link-only rollback:
-- compressing vertex `0` in `stateFourChain` (`0 -> 1 -> 3`, `2 -> 3`) rewrites `parent 0 := 3`,
-- so undoing only the last root link (`1 -> 3`, rank bumped) via `undoArr` resets `parent 1 := 1`
-- and `rank 3 := 1` yet leaves `parent 0 = 3` (keeping `0` falsely attached to `3`).
-- By contrast, `RollbackUnionFind` leaves `parent 0 = 1` across `same 0 3`, and `undoOne`
-- cleanly separates `{0, 1}` from `{2, 3}`.
example :
    let comp := compressWithSteps stateFourChain.uf ⟨0, by decide⟩
    let lastLink : UndoEntry 4 := { child := 1, winner := 3, rankBumped := true }
    let badArr := undoArr comp.forest.arr
      ((compressWithSteps_size stateFourChain.uf ⟨0, by decide⟩).trans stateFourChain.size_eq)
      lastLink
    let undone := undoOne rollbackFourChain
    comp.forest.parent 0 = 3 ∧
      Batteries.UnionFind.parentD badArr 1 = 1 ∧
      Batteries.UnionFind.rankD badArr 3 = 1 ∧
      Batteries.UnionFind.parentD badArr 0 = 3 ∧
      (RollbackUnionFind.same rollbackFourChain 0 3).answer = true ∧
      undone.parent 0 = 1 ∧
      undone.parent 1 = 1 ∧
      undone.rank 3 = 1 ∧
      undone.numComp = 2 ∧
      (RollbackUnionFind.same undone 0 3).answer = false ∧
      (RollbackUnionFind.same undone 0 1).answer = true := by
  decide

-- Scoped `grind` automation smoke test across the module boundary.
example {n : ℕ} (s : RollbackUnionFind.State n) (es : List (Fin n × Fin n)) :
    (rollbackTo (applyEdges s es).state s.mark).state = s ∧
      (rollbackTo (applyEdges s es).state s.mark).undos ≤ es.length ∧
      (applyEdges s es).parentInspections ≤ es.length * (2 * (Nat.log 2 n + 1)) := by
  grind

end RollbackUnionFindTests

section OfflineDynamicConnectivityTests

open Cslib.Algorithms.Lean.DynamicConnectivity

-- Overlapping copies of one edge: `(0, 1)` on `[0, 3)` and `[1, 4)` keeps `0` and `1` connected
-- across `t = 0, 1, 2, 3`, disconnects them at `t = 4`, and cleanly rolls back redundant unions.
example :
    let edges : List (TimedEdge 2) := [⟨0, 1, 0, 3⟩, ⟨0, 1, 1, 4⟩]
    let queries : List (ConnectivityQuery 2 5) :=
      [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨4, 0, 1⟩]
    let res := solve 2 5 edges queries
    res.answers = [true, true, true, true, false] ∧
      res.forestStats.queries = 5 ∧
      res.forestStats.undos ≤ res.forestStats.unions ∧
      res.overheadStats.treeNodesBuilt = 9 ∧
      res.overheadStats.dfsNodesVisited = 9 := by
  decide

-- Query at deletion endpoint `r`: edge `(0, 1)` on half-open `[1, 3)` is inactive at `t = 0`,
-- active at `t = 1, 2`, and inactive at the exclusive deletion endpoint `t = 3`.
example :
    let edges : List (TimedEdge 2) := [⟨0, 1, 1, 3⟩]
    let queries : List (ConnectivityQuery 2 4) :=
      [⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩]
    let res := solve 2 4 edges queries
    res.answers = [false, true, true, false] ∧
      res.forestStats.unions ≤ edges.length * (2 * Nat.log 2 4 + 2) ∧
      res.forestStats.undos ≤ res.forestStats.unions := by
  decide

-- Sibling subtree where a former path has disappeared: `(0, 1)` lives on `[0, 2)` (left subtree)
-- while `(1, 2)` lives on `[0, 4)` (root). Thus `0` reaches `2` at `t = 0, 1`, does not reach `2`
-- in the right sibling subtree `t = 2, 3`, while `1` still reaches `2` at `t = 2, 3`.
example :
    let edges : List (TimedEdge 3) := [⟨0, 1, 0, 2⟩, ⟨1, 2, 0, 4⟩]
    let queries : List (ConnectivityQuery 3 4) :=
      [⟨0, 0, 2⟩, ⟨1, 0, 2⟩, ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨2, 1, 2⟩, ⟨3, 1, 2⟩]
    let res := solve 3 4 edges queries
    res.answers = [true, true, false, false, true, true] ∧
      res.forestStats.queries = 6 ∧
      res.overheadStats.treeNodesBuilt = 7 ∧
      res.overheadStats.dfsNodesVisited = 7 := by
  decide

-- Out-of-order queries and multiple queries at the same timestamp (`[3, 0, 2, 2, 1]`) return exact
-- answers in original query order, with explicit checks on `forestStats` and `overheadStats`.
example :
    let edges : List (TimedEdge 4) :=
      [⟨0, 1, 0, 3⟩, ⟨1, 2, 1, 4⟩, ⟨2, 3, 2, 3⟩]
    let queries : List (ConnectivityQuery 4 4) :=
      [⟨3, 0, 2⟩, ⟨0, 0, 1⟩, ⟨2, 0, 3⟩, ⟨2, 1, 3⟩, ⟨1, 0, 2⟩]
    let res := solve 4 4 edges queries
    res.answers = [false, true, true, true, true] ∧
      res.forestStats.queries = 5 ∧
      res.forestStats.unions ≤ edges.length * (2 * Nat.log 2 4 + 2) ∧
      res.forestStats.undos ≤ res.forestStats.unions ∧
      res.forestStats.parentInspections ≤
        2 * (res.forestStats.unions + res.forestStats.queries) * (Nat.log 2 4 + 1) ∧
      res.overheadStats.verticesInit = 4 ∧
      res.overheadStats.timeSlotsInit = 4 ∧
      res.overheadStats.treeNodesBuilt = 7 ∧
      res.overheadStats.queryBucketSteps = 5 ∧
      res.overheadStats.dfsNodesVisited = 7 ∧
      res.overheadStats.intervalVisitSteps ≤ edges.length * (4 * Nat.log 2 4 + 5) := by
  decide

-- Boundary cases across the public module boundary: `T = 0` skips union-find initialization
-- (`verticesInit = 0`), plus self-loops, empty and reversed lifetimes, lifetimes extending past
-- `T`, `T = 1`, `n = 0`, and `n = 1`.
example :
    (solve 3 0 [⟨0, 1, 0, 5⟩] []).answers = [] ∧
      (solve 3 0 [⟨0, 1, 0, 5⟩] []).overheadStats.verticesInit = 0 ∧
      (solve 3 0 [⟨0, 1, 0, 5⟩] []).overheadStats.queryBucketSteps = 0 ∧
      (solve 0 1 [] []).answers = [] ∧
      (solve 0 1 [] []).overheadStats.treeNodesBuilt = 1 ∧
      (solve 1 1 [⟨0, 0, 0, 5⟩] [⟨0, 0, 0⟩]).answers = [true] ∧
      (solve 1 1 [⟨0, 0, 0, 5⟩] [⟨0, 0, 0⟩]).forestStats.undos = 0 ∧
      (solve 3 3 [⟨0, 0, 0, 3⟩, ⟨0, 1, 1, 1⟩, ⟨0, 1, 2, 0⟩, ⟨1, 2, 0, 10⟩]
        [⟨0, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 0, 2⟩]).answers = [false, true, false] := by
  decide

-- Scoped `grind` automation smoke test across the module boundary.
example {n T : ℕ} (edges : List (TimedEdge n)) (queries : List (ConnectivityQuery n T)) :
    (solve n T edges queries).answers.length = queries.length ∧
      (bucketQueries queries).buckets.size = T ∧
      (bucketQueries queries).steps = queries.length ∧
      (emptyTree n T).totalStoredEdges = 0 := by
  grind

end OfflineDynamicConnectivityTests

end CslibFrontierTests.DisjointSet
