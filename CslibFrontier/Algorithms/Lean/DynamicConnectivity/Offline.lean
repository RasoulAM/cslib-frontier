/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.DisjointSet.RollbackUnionFind
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import Mathlib.Data.Nat.Log

/-!
# Offline dynamic connectivity with rollback union-find

This module implements and verifies offline dynamic connectivity over a finite vertex set `Fin n`
and time horizon `[0, T)`. Each edge `e : TimedEdge n` is active on a half-open time interval
`[e.startTime, e.endTime)`, and each query `q : ConnectivityQuery n T` asks whether `q.u` and
`q.v` are reachable in the active simple graph `activeGraph edges q.time.val`.

The algorithm constructs a midpoint-split binary time interval tree `TimeTree n` over `[0, T)`
(`emptyTree`), decomposes each edge lifetime `[e.startTime, e.endTime)` into at most
`2 * Nat.log 2 T + 2` canonical tree intervals (`canonicalIntervals`, `insertEdge`, `insertEdges`),
buckets queries by timestamp while preserving their original query indices (`bucketQueries`), and
runs a depth-first traversal (`dfs`) carrying a single `RollbackUnionFind.State n`. Entering a
node saves a stack mark and applies its stored edges; leaving a node rolls back to that exact
mark, restoring every parent pointer, rank, component count, and undo history entry.

## Cost model and limitations

The structural records `ForestStats` and `OverheadStats` separate disjoint-set forest operations
(`unions`, `queries`, `undos`, `parentInspections`) from initialization and time-tree traversal
overhead (`verticesInit`, `timeSlotsInit`, `treeNodesBuilt`, `intervalVisitSteps`,
`queryBucketSteps`, `dfsNodesVisited`). All counters measure abstract operations in pure Lean
(matching `RollbackUnionFind`'s parent-inspection and undo accounting), not Word-RAM or multi-tape
Turing machine instruction counts, and exclude non-linear array-copy overhead if intermediate
arrays are shared.

## Main definitions

* `TimedEdge`, `TimedEdge.activeAt`, `TimedEdge.toWeightedEdge`, `TimedEdge.endpoints`: timed
  undirected edges with half-open lifetimes `[startTime, endTime)`.
* `ConnectivityQuery`, `IndexedQuery`: offline connectivity queries and index-preserving bucket
  entries.
* `activeEdges`, `activeGraph`: active edge multiset and active `SimpleGraph (Fin n)` at time `t`.
* `TimeTree`, `ValidTree`, `emptyTree`, `TimeTree.height`, `TimeTree.nodeCount`,
  `TimeTree.totalStoredEdges`, `pathEdges`: midpoint-split binary interval tree over `[0, T)`.
* `canonicalIntervals`, `InsertResult`, `insertEdge`, `insertEdges`: canonical interval
  decomposition and edge insertion into `TimeTree`.
* `BucketResult`, `bucketQueries`: index-preserving `O(T + Q)` grouping of queries by timestamp
  with exact step accounting.
* `ForestStats`, `OverheadStats`, `DfsResult`, `SolveResult`, `dfs`, `solve`: separated operation
  counters, DFS rollback solver, and top-level offline dynamic connectivity entry point.

## Main results

* `activeGraph_adj`: adjacency characterization of `activeGraph edges t`.
* `height_emptyTree`, `nodeCount_emptyTree`: exact height `Nat.clog 2 T` and node count
  `2 * T - 1` (for `0 < T`) of the midpoint-split time tree.
* `countP_canonicalIntervals_eq`: exact multiplicity `1` along the root-to-leaf path for `t` iff
  `l ≤ t ∧ t < r` (and `0` otherwise).
* `length_canonicalIntervals_le_height`, `length_canonicalIntervals_le`: at most
  `max 1 (2 * tree.height)` and `2 * Nat.log 2 (b - a) + 2` canonical intervals per lifetime.
* `insertEdge_validTree`, `insertEdge_totalStoredEdges`, `insertEdge_visits_le`: tree validity,
  stored-edge count, and `4 * tree.height + 1` node-visit bound for `insertEdge`.
* `pathEdges_insertEdge_perm`, `pathEdges_insertEdges_perm`: exact multiset (`List.Perm`)
  agreement between root-to-leaf stored edges at time `t` and `activeEdges edges t`.
* `size_bucketQueries`, `steps_bucketQueries`, `mem_bucketQueries_iff`, `sum_length_bucketQueries`:
  bucket array sizing, exact insertion-step accounting, membership, and query-count conservation.
* `dfs_spec`: 5-part DFS invariant (exact `RollbackUnionFind` restoration `s' = s`, preservation
  of answers outside `[a, b)`, agreement with `Kruskal.edgePartitionFrom` inside `[a, b)`,
  separated `ForestStats` bounds, and exact `dfsNodesVisited = tree.nodeCount`).
* `solve_answers_length`, `solve_answers_getElem_eq_true_iff`: exact answer-list length and
  `SimpleGraph.Reachable` soundness and completeness in original query order.
* `solve_forestStats_bounds`, `solve_overheadStats_bounds`: separated `O(E (1 + log T) + Q)`
  forest-operation, `O(1 + log n)` parent-inspection, and initialization/tree-traversal bounds.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 21][CLRS2009]
* [R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*][Tarjan1975]
* [E. D. Demaine, J. Iacono and S. Langerman, *Retroactive Data Structures*][DIL2007]
-/

public section

namespace Cslib.Algorithms.Lean.DynamicConnectivity

open Cslib.DataStructure.DisjointSet
open Cslib.DataStructure.DisjointSet.RollbackUnionFind
open Cslib.Algorithms.Lean

/-! ### Timed edges, connectivity queries, and active graphs -/

/-- An undirected edge on `Fin n` active on the half-open time interval `[startTime, endTime)`.
Empty intervals (`endTime ≤ startTime`) are never active, and intervals extending past the horizon
clip cleanly to `[0, T)`. -/
@[ext]
structure TimedEdge (n : ℕ) where
  /-- First endpoint. -/
  u : Fin n
  /-- Second endpoint. -/
  v : Fin n
  /-- Inclusive activation timestamp. -/
  startTime : ℕ
  /-- Exclusive deactivation timestamp. -/
  endTime : ℕ
  deriving DecidableEq, Repr

namespace TimedEdge

/-- Whether `e` is active at timestamp `t`, i.e., `e.startTime ≤ t ∧ t < e.endTime`. -/
@[expose] def activeAt {n : ℕ} (e : TimedEdge n) (t : ℕ) : Bool :=
  decide (e.startTime ≤ t ∧ t < e.endTime)

/-- Boolean characterization of `TimedEdge.activeAt`. -/
@[simp, scoped grind =]
theorem activeAt_eq_true {n : ℕ} (e : TimedEdge n) (t : ℕ) :
    e.activeAt t = true ↔ e.startTime ≤ t ∧ t < e.endTime := by
  simp [activeAt]

/-- Project a timed edge to an unweighted `Kruskal.WeightedEdge n Unit`. -/
@[expose] def toWeightedEdge {n : ℕ} (e : TimedEdge n) : Kruskal.WeightedEdge n Unit :=
  { u := e.u, v := e.v, weight := () }

/-- Endpoint pair `(e.u, e.v)` for `RollbackUnionFind.applyEdges`. -/
@[expose] def endpoints {n : ℕ} (e : TimedEdge n) : Fin n × Fin n :=
  (e.u, e.v)

end TimedEdge

/-- An offline connectivity query asking whether `u` and `v` lie in the same connected component
at timestamp `time : Fin T`. -/
@[ext]
structure ConnectivityQuery (n T : ℕ) where
  /-- Timestamp at which connectivity is queried. -/
  time : Fin T
  /-- First queried vertex. -/
  u : Fin n
  /-- Second queried vertex. -/
  v : Fin n
  deriving DecidableEq, Repr

/-- A query tagged with its original position `idx : Fin Q` in the input query list so that answers
are written back in exact query order. -/
@[ext]
structure IndexedQuery (n Q : ℕ) where
  /-- Original index of the query in the input list. -/
  idx : Fin Q
  /-- First queried vertex. -/
  u : Fin n
  /-- Second queried vertex. -/
  v : Fin n
  deriving DecidableEq, Repr

/-- The sublist of `edges` active at timestamp `t`. -/
@[expose] def activeEdges {n : ℕ} (edges : List (TimedEdge n)) (t : ℕ) : List (TimedEdge n) :=
  edges.filter (fun e => e.activeAt t)

/-- No edges are active in an empty list. -/
@[simp, scoped grind =]
theorem activeEdges_nil {n : ℕ} (t : ℕ) : activeEdges ([] : List (TimedEdge n)) t = [] := rfl

/-- Recursive unfolding of `activeEdges` on a cons cell. -/
@[simp, scoped grind =]
theorem activeEdges_cons {n : ℕ} (e : TimedEdge n) (edges : List (TimedEdge n)) (t : ℕ) :
    activeEdges (e :: edges) t =
      if e.activeAt t then e :: activeEdges edges t else activeEdges edges t := by
  simp only [activeEdges, List.filter_cons]

/-- Membership in `activeEdges edges t`. -/
@[simp, scoped grind =]
theorem mem_activeEdges {n : ℕ} (edges : List (TimedEdge n)) (t : ℕ) (e : TimedEdge n) :
    e ∈ activeEdges edges t ↔ e ∈ edges ∧ e.startTime ≤ t ∧ t < e.endTime := by
  simp [activeEdges]

/-- The simple graph on `Fin n` spanned by the edges active at timestamp `t` (discarding
self-loops and collapsing parallel copies). -/
@[expose] def activeGraph {n : ℕ} (edges : List (TimedEdge n)) (t : ℕ) : SimpleGraph (Fin n) :=
  Kruskal.toSimpleGraph ((activeEdges edges t).map TimedEdge.toWeightedEdge)

/-- Exact adjacency characterization of `activeGraph edges t`. -/
theorem activeGraph_adj {n : ℕ} (edges : List (TimedEdge n)) (t : ℕ) (x y : Fin n) :
    (activeGraph edges t).Adj x y ↔
      (∃ e ∈ edges, e.startTime ≤ t ∧ t < e.endTime ∧
        ((e.u = x ∧ e.v = y) ∨ (e.u = y ∧ e.v = x))) ∧ x ≠ y := by
  rw [activeGraph, Kruskal.toSimpleGraph_adj, List.map_map]
  simp only [List.mem_map, Function.comp, mem_activeEdges, Kruskal.WeightedEdge.sym2_eq,
    TimedEdge.toWeightedEdge, Sym2.eq_iff]
  exact ⟨fun ⟨⟨e, ⟨he, hs, ht⟩, hxy⟩, hne⟩ => ⟨⟨e, he, hs, ht, hxy⟩, hne⟩,
    fun ⟨⟨e, he, hs, ht, hxy⟩, hne⟩ => ⟨⟨e, ⟨he, hs, ht⟩, hxy⟩, hne⟩⟩

/-! ### Midpoint-split time interval tree -/

/-- A binary segment tree over half-open time intervals, storing edges whose lifetimes cover each
node's interval. -/
inductive TimeTree (n : ℕ) where
  /-- Leaf covering the unit interval `[t, t + 1)`. -/
  | leaf (t : ℕ) (edges : List (TimedEdge n)) : TimeTree n
  /-- Internal node covering `[a, b)` with midpoint split at `(a + b) / 2`. -/
  | node (a b : ℕ) (edges : List (TimedEdge n)) (left right : TimeTree n) : TimeTree n
  deriving Repr

/-- Structural validity invariant asserting that `tree` is the exact midpoint-split binary interval
tree over `[a, b)` with `a < b`. -/
inductive ValidTree {n : ℕ} : ℕ → ℕ → TimeTree n → Prop where
  /-- A leaf covers a single timestamp `[a, a + 1)`. -/
  | leaf (a : ℕ) (es : List (TimedEdge n)) : ValidTree a (a + 1) (.leaf a es)
  /-- An internal node covers `[a, b)` with `a + 1 < b` and splits at `(a + b) / 2`. -/
  | node {a b : ℕ} (hab : a + 1 < b) (es : List (TimedEdge n)) {left right : TimeTree n}
      (hleft : ValidTree a ((a + b) / 2) left) (hright : ValidTree ((a + b) / 2) b right) :
      ValidTree a b (.node a b es left right)

namespace TimeTree

/-- Height (longest root-to-leaf edge count) of a `TimeTree`. -/
@[expose] def height {n : ℕ} : TimeTree n → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ left right => max left.height right.height + 1

/-- Height of a leaf is `0`. -/
@[simp, scoped grind =] theorem height_leaf {n : ℕ} (t : ℕ) (es : List (TimedEdge n)) :
    (TimeTree.leaf t es).height = 0 := rfl

/-- Height of an internal node is `max left.height right.height + 1`. -/
@[simp, scoped grind =] theorem height_node {n : ℕ} (a b : ℕ) (es : List (TimedEdge n))
    (left right : TimeTree n) :
    (TimeTree.node a b es left right).height = max left.height right.height + 1 := rfl

/-- Total number of nodes (leaves plus internal nodes) in a `TimeTree`. -/
@[expose] def nodeCount {n : ℕ} : TimeTree n → ℕ
  | .leaf _ _ => 1
  | .node _ _ _ left right => 1 + left.nodeCount + right.nodeCount

/-- A leaf has node count `1`. -/
@[simp, scoped grind =] theorem nodeCount_leaf {n : ℕ} (t : ℕ) (es : List (TimedEdge n)) :
    (TimeTree.leaf t es).nodeCount = 1 := rfl

/-- Node count of an internal node. -/
@[simp, scoped grind =] theorem nodeCount_node {n : ℕ} (a b : ℕ) (es : List (TimedEdge n))
    (left right : TimeTree n) :
    (TimeTree.node a b es left right).nodeCount = 1 + left.nodeCount + right.nodeCount := rfl

/-- Sum of stored edge-list lengths across all nodes of a `TimeTree`. -/
@[expose] def totalStoredEdges {n : ℕ} : TimeTree n → ℕ
  | .leaf _ es => es.length
  | .node _ _ es left right => es.length + left.totalStoredEdges + right.totalStoredEdges

/-- Stored edge count of a leaf. -/
@[simp, scoped grind =] theorem totalStoredEdges_leaf {n : ℕ} (t : ℕ) (es : List (TimedEdge n)) :
    (TimeTree.leaf t es).totalStoredEdges = es.length := rfl

/-- Stored edge count of an internal node. -/
@[simp, scoped grind =] theorem totalStoredEdges_node {n : ℕ} (a b : ℕ) (es : List (TimedEdge n))
    (left right : TimeTree n) :
    (TimeTree.node a b es left right).totalStoredEdges =
      es.length + left.totalStoredEdges + right.totalStoredEdges := rfl

end TimeTree

private theorem validTree_height_pos {n a b : ℕ} {tree : TimeTree n}
    (h : ValidTree a b tree) (hlt : a + 1 < b) : 1 ≤ tree.height := by
  cases h with
  | leaf => omega
  | node => simp

/-- Exact height of any valid midpoint-split tree over `[a, b)`: `Nat.clog 2 (b - a)`. -/
theorem ValidTree.height_eq_clog {n a b : ℕ} {tree : TimeTree n} (h : ValidTree a b tree) :
    tree.height = Nat.clog 2 (b - a) := by
  induction h with
  | leaf a _ =>
    rw [TimeTree.height_leaf, show a + 1 - a = 1 by omega, Nat.clog_one_right]
  | @node a b hab _ left right _ _ ihl ihr =>
    have hml : (a + b) / 2 - a = (b - a) / 2 := by omega
    have hmr : b - (a + b) / 2 = (b - a + 1) / 2 := by omega
    have hmono : Nat.clog 2 ((b - a) / 2) ≤ Nat.clog 2 ((b - a + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    rw [TimeTree.height_node, ihl, ihr, hml, hmr, Nat.max_eq_right hmono,
      Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < b - a),
      show (b - a + 2 - 1) / 2 = (b - a + 1) / 2 by omega]

/-- Exact node count of any valid midpoint-split tree over `[a, b)`: `2 * (b - a) - 1`. -/
theorem ValidTree.nodeCount_eq {n a b : ℕ} {tree : TimeTree n} (h : ValidTree a b tree) :
    tree.nodeCount = 2 * (b - a) - 1 := by
  induction h with
  | leaf a _ => simp
  | @node a b hab _ left right _ _ ihl ihr =>
    rw [TimeTree.nodeCount_node, ihl, ihr]
    omega

private def buildTreeGo {n : ℕ} : ℕ → ℕ → ℕ → TimeTree n :=
  Nat.rec
    (fun a _ => .leaf a [])
    (fun _ ih a b =>
      if a + 1 < b then
        let m := (a + b) / 2
        .node a b [] (ih a m) (ih m b)
      else
        .leaf a [])

/-- Build an empty midpoint-split time interval tree covering `[0, T)` in `O(log T)` recursion
depth. -/
@[expose] def emptyTree (n T : ℕ) : TimeTree n :=
  -- Inline `Nat.rec` so `emptyTree` stays `@[expose]` without exposing an arbitrary-fuel helper.
  let go : ℕ → ℕ → ℕ → TimeTree n :=
    Nat.rec
      (fun a _ => .leaf a [])
      (fun _ ih a b =>
        if a + 1 < b then
          let m := (a + b) / 2
          .node a b [] (ih a m) (ih m b)
        else
          .leaf a [])
  go (Nat.clog 2 T) 0 T

private theorem validTree_buildTreeGo {n : ℕ} :
    ∀ (fuel a b : ℕ), a < b → b - a ≤ 2 ^ fuel → ValidTree a b (buildTreeGo (n := n) fuel a b)
  | 0, a, b, hlt, hle => by
    obtain rfl : b = a + 1 := by omega
    exact ValidTree.leaf a []
  | fuel + 1, a, b, hlt, hle => by
    dsimp only [buildTreeGo]
    split_ifs with h
    · have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      exact ValidTree.node h []
        (validTree_buildTreeGo fuel a ((a + b) / 2) (by omega) (by omega))
        (validTree_buildTreeGo fuel ((a + b) / 2) b (by omega) (by omega))
    · obtain rfl : b = a + 1 := by omega
      exact ValidTree.leaf a []

/-- For every `0 < T`, `emptyTree n T` is a valid midpoint-split tree over `[0, T)`. -/
theorem validTree_emptyTree (n : ℕ) {T : ℕ} (hT : 0 < T) : ValidTree 0 T (emptyTree n T) :=
  validTree_buildTreeGo (Nat.clog 2 T) 0 T hT (by simpa using Nat.le_pow_clog (by decide) T)

/-- Exact height of `emptyTree n T`: `Nat.clog 2 T`. -/
theorem height_emptyTree (n T : ℕ) :
    (emptyTree n T).height = Nat.clog 2 T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [emptyTree]
  · simpa using (validTree_emptyTree n hT).height_eq_clog

/-- Exact node count of `emptyTree n T` for `0 < T`: `2 * T - 1`. -/
theorem nodeCount_emptyTree (n : ℕ) {T : ℕ} (hT : 0 < T) :
    (emptyTree n T).nodeCount = 2 * T - 1 := by
  simpa using (validTree_emptyTree n hT).nodeCount_eq

private theorem totalStoredEdges_buildTreeGo {n : ℕ} :
    ∀ (fuel a b : ℕ), (buildTreeGo (n := n) fuel a b).totalStoredEdges = 0
  | 0, _, _ => rfl
  | fuel + 1, a, b => by
    dsimp only [buildTreeGo]
    split_ifs
    · simp only [TimeTree.totalStoredEdges_node, List.length_nil, Nat.zero_add]
      exact congrArg₂ (· + ·) (totalStoredEdges_buildTreeGo fuel a ((a + b) / 2))
        (totalStoredEdges_buildTreeGo fuel ((a + b) / 2) b)
    · rfl

/-- `emptyTree n T` stores `0` edges. -/
@[simp, scoped grind =] theorem totalStoredEdges_emptyTree (n T : ℕ) :
    (emptyTree n T).totalStoredEdges = 0 :=
  totalStoredEdges_buildTreeGo (Nat.clog 2 T) 0 T

/-- Concatenate all edges stored along the root-to-leaf path for timestamp `t` in `tree`. -/
@[expose] def pathEdges {n : ℕ} : TimeTree n → ℕ → List (TimedEdge n)
  | .leaf _ es, _ => es
  | .node a b es left right, t =>
    es ++ if t < (a + b) / 2 then pathEdges left t else pathEdges right t

/-- Path edges at a leaf. -/
@[simp, scoped grind =] theorem pathEdges_leaf {n : ℕ} (a : ℕ) (es : List (TimedEdge n)) (t : ℕ) :
    pathEdges (.leaf a es) t = es := rfl

/-- Path edges at an internal node. -/
@[simp, scoped grind =] theorem pathEdges_node {n : ℕ} (a b : ℕ) (es : List (TimedEdge n))
    (left right : TimeTree n) (t : ℕ) :
    pathEdges (.node a b es left right) t =
      es ++ if t < (a + b) / 2 then pathEdges left t else pathEdges right t := rfl

private theorem pathEdges_buildTreeGo {n : ℕ} :
    ∀ (fuel a b t : ℕ), pathEdges (buildTreeGo (n := n) fuel a b) t = []
  | 0, _, _, _ => rfl
  | fuel + 1, a, b, t => by
    dsimp only [buildTreeGo]
    split_ifs
    · simp only [pathEdges_node, List.nil_append]
      split_ifs
      · exact pathEdges_buildTreeGo fuel a ((a + b) / 2) t
      · exact pathEdges_buildTreeGo fuel ((a + b) / 2) b t
    · rfl

/-- Every root-to-leaf path in `emptyTree n T` has no edges. -/
@[simp, scoped grind =] theorem pathEdges_emptyTree (n T t : ℕ) :
    pathEdges (emptyTree n T) t = [] :=
  pathEdges_buildTreeGo (Nat.clog 2 T) 0 T t

/-! ### Canonical interval decomposition and edge insertion -/

/-- Canonical dyadic-style interval decomposition of the half-open query range `[l, r)` over the
node intervals of `tree`. -/
@[expose] def canonicalIntervals {n : ℕ} (tree : TimeTree n) (l r : ℕ) : List (ℕ × ℕ) :=
  match tree with
  | .leaf t _ => if l ≤ t ∧ t + 1 ≤ r then [(t, t + 1)] else []
  | .node a b _ left right =>
    if r ≤ a ∨ b ≤ l ∨ r ≤ l then []
    else if l ≤ a ∧ b ≤ r then [(a, b)]
    else canonicalIntervals left l r ++ canonicalIntervals right l r

private theorem canonicalIntervals_eq_nil_of_disjoint {n a b : ℕ} {tree : TimeTree n}
    (ht : ValidTree a b tree) {l r : ℕ} (hd : r ≤ a ∨ b ≤ l ∨ r ≤ l) :
    canonicalIntervals tree l r = [] := by
  cases ht with
  | leaf a _ => simp only [canonicalIntervals, ite_eq_right_iff]; omega
  | node _ _ _ _ => simp [canonicalIntervals, hd]

private theorem canonicalIntervals_eq_singleton_of_cover {n a b : ℕ} {tree : TimeTree n}
    (ht : ValidTree a b tree) {l r : ℕ} (hl : l ≤ a) (hr : b ≤ r) :
    canonicalIntervals tree l r = [(a, b)] := by
  cases ht with
  | leaf a _ => simp [canonicalIntervals, hl, hr]
  | node hab _ _ _ =>
    have hnd : ¬(r ≤ a ∨ b ≤ l ∨ r ≤ l) := by omega
    simp [canonicalIntervals, hnd, hl, hr]

private theorem mem_canonicalIntervals_sub {n a b : ℕ} {tree : TimeTree n}
    (ht : ValidTree a b tree) {l r : ℕ} {I : ℕ × ℕ} (hI : I ∈ canonicalIntervals tree l r) :
    a ≤ I.1 ∧ I.2 ≤ b := by
  induction ht with
  | leaf a _ =>
    simp only [canonicalIntervals] at hI
    split_ifs at hI
    · simp only [List.mem_singleton] at hI; subst hI; exact ⟨le_rfl, le_rfl⟩
    · simp at hI
  | @node a b hab _ left right _ _ ihl ihr =>
    simp only [canonicalIntervals] at hI
    split_ifs at hI
    · simp at hI
    · simp only [List.mem_singleton] at hI; subst hI; exact ⟨le_rfl, le_rfl⟩
    · rcases List.mem_append.mp hI with hl | hr
      · have h := ihl hl; omega
      · have h := ihr hr; omega

private theorem countP_canonicalIntervals_outside {n a b : ℕ} {tree : TimeTree n}
    (ht : ValidTree a b tree) (l r t : ℕ) (hout : t < a ∨ b ≤ t) :
    (canonicalIntervals tree l r).countP (fun I => decide (I.1 ≤ t ∧ t < I.2)) = 0 := by
  rw [List.countP_eq_zero]
  intro I hI
  have := mem_canonicalIntervals_sub ht hI
  simp
  omega

/-- Exact-once root-to-leaf coverage of `canonicalIntervals`: for any `t ∈ [a, b)`, the canonical
decomposition of `[l, r)` contains `1` interval covering `t` if `l ≤ t < r`, and `0` otherwise. -/
theorem countP_canonicalIntervals_eq {n a b : ℕ} {tree : TimeTree n}
    (ht : ValidTree a b tree) (l r t : ℕ) (ha : a ≤ t) (hb : t < b) :
    (canonicalIntervals tree l r).countP (fun I => decide (I.1 ≤ t ∧ t < I.2)) =
      if l ≤ t ∧ t < r then 1 else 0 := by
  induction ht with
  | leaf a _ =>
    have hta : t = a := by omega
    subst hta
    by_cases h : l ≤ t ∧ t < r
    · simp [canonicalIntervals, h]
    · simp [canonicalIntervals, h]
  | @node a b hab _ left right hleft hright ihl ihr =>
    simp only [canonicalIntervals]
    by_cases hd : r ≤ a ∨ b ≤ l ∨ r ≤ l
    · have hnt : ¬(l ≤ t ∧ t < r) := by omega
      simp [hd, hnt]
    · by_cases hc : l ≤ a ∧ b ≤ r
      · have htr : l ≤ t ∧ t < r := by omega
        simp [hd, hc, htr, ha, hb]
      · simp only [hd, hc, ↓reduceIte, List.countP_append]
        by_cases htm : t < (a + b) / 2
        · rw [countP_canonicalIntervals_outside hright l r t (Or.inl htm), Nat.add_zero]
          exact ihl ha htm
        · rw [countP_canonicalIntervals_outside hleft l r t (Or.inr (by omega)), Nat.zero_add]
          exact ihr (by omega) hb

private theorem length_canonicalIntervals_one_sided {n a b : ℕ} {tree : TimeTree n}
    (ht : ValidTree a b tree) {l r : ℕ} (hside : l ≤ a ∨ b ≤ r) :
    (canonicalIntervals tree l r).length ≤ max 1 tree.height := by
  induction ht with
  | leaf _ _ =>
    simp only [canonicalIntervals, TimeTree.height_leaf]
    split_ifs <;> simp
  | @node a b hab _ left right hleft hright ihl ihr =>
    simp only [canonicalIntervals, TimeTree.height_node]
    split_ifs with hd hc
    · simp
    · simp
    · rw [List.length_append]
      rcases hside with hla | hbr
      · by_cases hrm : r ≤ (a + b) / 2
        · rw [canonicalIntervals_eq_nil_of_disjoint hright (Or.inl hrm), List.length_nil]
          have := ihl (Or.inl hla)
          omega
        · rw [canonicalIntervals_eq_singleton_of_cover hleft hla (by omega), List.length_singleton]
          have := validTree_height_pos hright (by omega)
          have := ihr (Or.inl (by omega))
          omega
      · by_cases hml : (a + b) / 2 ≤ l
        · rw [canonicalIntervals_eq_nil_of_disjoint hleft (Or.inr (Or.inl hml)), List.length_nil]
          have := ihr (Or.inr hbr)
          omega
        · rw [canonicalIntervals_eq_singleton_of_cover hright (by omega) hbr, List.length_singleton]
          have := validTree_height_pos hleft (by omega)
          have := ihl (Or.inr (by omega))
          omega

/-- Height-parameterized canonical interval bound: any interval `[l, r)` decomposes into at most
`max 1 (2 * tree.height)` canonical nodes. -/
theorem length_canonicalIntervals_le_height {n a b : ℕ} {tree : TimeTree n}
    (ht : ValidTree a b tree) (l r : ℕ) :
    (canonicalIntervals tree l r).length ≤ max 1 (2 * tree.height) := by
  induction ht with
  | leaf _ _ => simp only [canonicalIntervals, TimeTree.height_leaf]; split_ifs <;> simp
  | @node a b hab _ left right hleft hright ihl ihr =>
    simp only [canonicalIntervals, TimeTree.height_node]
    split_ifs with hd hc
    · simp
    · simp
    · rw [List.length_append]
      by_cases hrm : r ≤ (a + b) / 2
      · rw [canonicalIntervals_eq_nil_of_disjoint hright (Or.inl hrm), List.length_nil]
        have := ihl; omega
      · by_cases hml : (a + b) / 2 ≤ l
        · rw [canonicalIntervals_eq_nil_of_disjoint hleft (Or.inr (Or.inl hml)), List.length_nil]
          have := ihr; omega
        · have hl := length_canonicalIntervals_one_sided hleft (l := l) (r := r) (Or.inr (by omega))
          have hr :=
            length_canonicalIntervals_one_sided hright (l := l) (r := r) (Or.inl (by omega))
          omega

/-- Logarithmic canonical interval bound: over any valid tree on `[a, b)`, every half-open
interval `[l, r)` decomposes into at most `2 * Nat.log 2 (b - a) + 2` canonical nodes. -/
theorem length_canonicalIntervals_le {n a b : ℕ} {tree : TimeTree n}
    (ht : ValidTree a b tree) (l r : ℕ) :
    (canonicalIntervals tree l r).length ≤ 2 * Nat.log 2 (b - a) + 2 := by
  have h1 := length_canonicalIntervals_le_height ht l r
  have h2 := ht.height_eq_clog
  have h3 : Nat.clog 2 (b - a) ≤ Nat.log 2 (b - a) + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) (b - a)).le
  omega

scoped grind_pattern length_canonicalIntervals_le =>
  ValidTree a b tree, (canonicalIntervals tree l r).length

/-- Result of inserting one or more timed edges into a `TimeTree`, pairing the updated tree with
the number of interval-tree nodes visited during insertion. -/
@[ext]
structure InsertResult (n : ℕ) where
  /-- Updated time interval tree. -/
  tree : TimeTree n
  /-- Number of tree nodes visited during insertion. -/
  visits : ℕ
  deriving Repr

/-- Insert a single timed edge `e` into the canonical intervals of `tree` covering
`[e.startTime, e.endTime)`, recording the number of tree nodes visited. -/
@[expose] def insertEdge {n : ℕ} (e : TimedEdge n) : TimeTree n → InsertResult n
  | .leaf t es =>
    if e.startTime ≤ t ∧ t + 1 ≤ e.endTime then { tree := .leaf t (e :: es), visits := 1 }
    else { tree := .leaf t es, visits := 1 }
  | .node a b es left right =>
    if e.endTime ≤ a ∨ b ≤ e.startTime ∨ e.endTime ≤ e.startTime then
      { tree := .node a b es left right, visits := 1 }
    else if e.startTime ≤ a ∧ b ≤ e.endTime then
      { tree := .node a b (e :: es) left right, visits := 1 }
    else
      let rl := insertEdge e left
      let rr := insertEdge e right
      { tree := .node a b es rl.tree rr.tree, visits := 1 + rl.visits + rr.visits }

/-- `insertEdge` preserves structural tree validity. -/
theorem insertEdge_validTree {n a b : ℕ} {tree : TimeTree n} (ht : ValidTree a b tree)
    (e : TimedEdge n) : ValidTree a b (insertEdge e tree).tree := by
  induction ht with
  | leaf a es => simp only [insertEdge]; split_ifs <;> exact ValidTree.leaf a _
  | node hab es _ _ ihl ihr =>
    simp only [insertEdge]
    split_ifs
    · exact ValidTree.node hab es ‹_› ‹_›
    · exact ValidTree.node hab (e :: es) ‹_› ‹_›
    · exact ValidTree.node hab es ihl ihr

/-- `insertEdge` increases `totalStoredEdges` by exactly `(canonicalIntervals tree ...).length`. -/
theorem insertEdge_totalStoredEdges {n : ℕ} (e : TimedEdge n) (tree : TimeTree n) :
    (insertEdge e tree).tree.totalStoredEdges =
      tree.totalStoredEdges + (canonicalIntervals tree e.startTime e.endTime).length := by
  induction tree with
  | leaf _ _ => simp only [insertEdge, canonicalIntervals]; split_ifs <;> simp
  | node _ _ _ _ _ ihl ihr =>
    simp only [insertEdge, canonicalIntervals]
    split_ifs <;> simp [ihl, ihr] <;> omega

private theorem insertEdge_visits_eq_one_of_disjoint {n a b : ℕ} {tree : TimeTree n}
    (ht : ValidTree a b tree) (e : TimedEdge n)
    (hd : e.endTime ≤ a ∨ b ≤ e.startTime ∨ e.endTime ≤ e.startTime) :
    (insertEdge e tree).visits = 1 := by
  cases ht with
  | leaf _ _ => simp only [insertEdge]; split_ifs <;> rfl
  | node _ _ _ _ => simp [insertEdge, hd]

private theorem insertEdge_visits_eq_one_of_cover {n a b : ℕ} {tree : TimeTree n}
    (ht : ValidTree a b tree) (e : TimedEdge n) (hl : e.startTime ≤ a) (hr : b ≤ e.endTime) :
    (insertEdge e tree).visits = 1 := by
  cases ht with
  | leaf _ _ => simp only [insertEdge]; split_ifs <;> rfl
  | node hab _ _ _ =>
    have hnd : ¬(e.endTime ≤ a ∨ b ≤ e.startTime ∨ e.endTime ≤ e.startTime) := by omega
    simp [insertEdge, hnd, hl, hr]

private theorem insertEdge_visits_one_sided {n a b : ℕ} {tree : TimeTree n}
    (ht : ValidTree a b tree) (e : TimedEdge n) (hside : e.startTime ≤ a ∨ b ≤ e.endTime) :
    (insertEdge e tree).visits ≤ 2 * tree.height + 1 := by
  induction ht with
  | leaf _ _ => simp only [insertEdge, TimeTree.height_leaf]; split_ifs <;> simp
  | @node a b hab _ left right hleft hright ihl ihr =>
    simp only [insertEdge, TimeTree.height_node]
    split_ifs with hd hc
    · simp
    · simp
    · dsimp only
      rcases hside with hla | hbr
      · by_cases hrm : e.endTime ≤ (a + b) / 2
        · have hr1 := insertEdge_visits_eq_one_of_disjoint hright e (Or.inl hrm)
          have := ihl (Or.inl hla); omega
        · have hl1 := insertEdge_visits_eq_one_of_cover hleft e hla (by omega)
          have := ihr (Or.inl (by omega)); omega
      · by_cases hml : (a + b) / 2 ≤ e.startTime
        · have hl1 := insertEdge_visits_eq_one_of_disjoint hleft e (Or.inr (Or.inl hml))
          have := ihr (Or.inr hbr); omega
        · have hr1 := insertEdge_visits_eq_one_of_cover hright e (by omega) hbr
          have := ihl (Or.inr (by omega)); omega

/-- Insertion of a single timed edge visits at most `4 * tree.height + 1` nodes. -/
theorem insertEdge_visits_le {n a b : ℕ} {tree : TimeTree n} (ht : ValidTree a b tree)
    (e : TimedEdge n) : (insertEdge e tree).visits ≤ 4 * tree.height + 1 := by
  induction ht with
  | leaf _ _ => simp only [insertEdge, TimeTree.height_leaf]; split_ifs <;> simp
  | @node a b hab _ left right hleft hright ihl ihr =>
    simp only [insertEdge, TimeTree.height_node]
    split_ifs with hd hc
    · simp
    · simp
    · dsimp only
      by_cases hrm : e.endTime ≤ (a + b) / 2
      · have hr1 := insertEdge_visits_eq_one_of_disjoint hright e (Or.inl hrm)
        omega
      · by_cases hml : (a + b) / 2 ≤ e.startTime
        · have hl1 := insertEdge_visits_eq_one_of_disjoint hleft e (Or.inr (Or.inl hml))
          omega
        · have hl := insertEdge_visits_one_sided hleft e (Or.inr (by omega))
          have hr := insertEdge_visits_one_sided hright e (Or.inl (by omega))
          omega

scoped grind_pattern insertEdge_visits_le =>
  ValidTree a b tree, (insertEdge e tree).visits

private theorem perm_append_ite {α : Type*} (es l₁ l₂ : List α) (e : α) (b : Bool)
    (h : l₁.Perm (if b then e :: l₂ else l₂)) :
    (es ++ l₁).Perm (if b then e :: (es ++ l₂) else es ++ l₂) := by
  cases b
  · simpa using h.append_left es
  · simpa using (h.append_left es).trans List.perm_middle

/-- Root-to-leaf path multiset invariant for `insertEdge`: for `t ∈ [a, b)`, inserting `e`
prepends `e` up to permutation iff `e.activeAt t = true`. -/
theorem pathEdges_insertEdge_perm {n a b : ℕ} {tree : TimeTree n} (ht : ValidTree a b tree)
    (e : TimedEdge n) {t : ℕ} (ha : a ≤ t) (hb : t < b) :
    (pathEdges (insertEdge e tree).tree t).Perm
      (if e.activeAt t then e :: pathEdges tree t else pathEdges tree t) := by
  induction ht with
  | leaf a es =>
    have hta : t = a := by omega
    subst hta
    by_cases h : e.activeAt t = true
    · have hact := (TimedEdge.activeAt_eq_true e t).mp h
      simp [insertEdge, h, hact.1, Nat.succ_le_of_lt hact.2]
    · have hf : e.activeAt t = false := Bool.eq_false_iff.mpr h
      have h' : ¬(e.startTime ≤ t ∧ t + 1 ≤ e.endTime) := fun hc =>
        h ((TimedEdge.activeAt_eq_true e t).mpr ⟨hc.1, by omega⟩)
      simp only [insertEdge, h', ↓reduceIte, pathEdges_leaf, hf, Bool.false_eq_true]
      exact List.Perm.refl es
  | @node a b hab es left right _ _ ihl ihr =>
    simp only [insertEdge]
    by_cases hd : e.endTime ≤ a ∨ b ≤ e.startTime ∨ e.endTime ≤ e.startTime
    · have hnf : e.activeAt t = false := Bool.eq_false_iff.mpr fun h => by
        have := (TimedEdge.activeAt_eq_true e t).mp h
        omega
      simp [hd, hnf]
    · by_cases hc : e.startTime ≤ a ∧ b ≤ e.endTime
      · have htr : e.activeAt t = true := (TimedEdge.activeAt_eq_true e t).mpr ⟨by omega, by omega⟩
        simp [hd, hc, htr]
      · simp only [hd, hc, ↓reduceIte, pathEdges_node]
        by_cases htm : t < (a + b) / 2
        · simpa only [htm, ↓reduceIte] using perm_append_ite es _ _ e (e.activeAt t) (ihl ha htm)
        · simpa only [htm, ↓reduceIte] using
            perm_append_ite es _ _ e (e.activeAt t) (ihr (by omega) hb)

/-- Insert a list of timed edges into `tree`, accumulating total tree-node visits. -/
@[expose] def insertEdges {n : ℕ} : List (TimedEdge n) → TimeTree n → InsertResult n
  | [], tree => { tree := tree, visits := 0 }
  | e :: es, tree =>
    let r₁ := insertEdge e tree
    let r₂ := insertEdges es r₁.tree
    { tree := r₂.tree, visits := r₁.visits + r₂.visits }

/-- Inserting no edges leaves `tree` unchanged with `0` visits. -/
@[simp, scoped grind =]
theorem insertEdges_nil {n : ℕ} (tree : TimeTree n) :
    insertEdges ([] : List (TimedEdge n)) tree = { tree := tree, visits := 0 } := rfl

/-- Recursive unfolding of `insertEdges`. -/
@[simp, scoped grind =]
theorem insertEdges_cons {n : ℕ} (e : TimedEdge n) (es : List (TimedEdge n)) (tree : TimeTree n) :
    insertEdges (e :: es) tree =
      { tree := (insertEdges es (insertEdge e tree).tree).tree
        visits := (insertEdge e tree).visits + (insertEdges es (insertEdge e tree).tree).visits } :=
  rfl

/-- `insertEdges` preserves structural tree validity. -/
theorem insertEdges_validTree {n a b : ℕ} {tree : TimeTree n} (ht : ValidTree a b tree)
    (edges : List (TimedEdge n)) : ValidTree a b (insertEdges edges tree).tree := by
  induction edges generalizing tree with
  | nil => exact ht
  | cons e es ih => exact ih (insertEdge_validTree ht e)

/-- Stored edge bound after `insertEdges`: each inserted edge contributes at most
`2 * Nat.log 2 (b - a) + 2` stored entries. -/
theorem insertEdges_totalStoredEdges_le {n a b : ℕ} {tree : TimeTree n} (ht : ValidTree a b tree)
    (edges : List (TimedEdge n)) :
    (insertEdges edges tree).tree.totalStoredEdges ≤
      tree.totalStoredEdges + edges.length * (2 * Nat.log 2 (b - a) + 2) := by
  induction edges generalizing tree with
  | nil => simp
  | cons e es ih =>
    have h1 := insertEdge_totalStoredEdges e tree
    have h2 := length_canonicalIntervals_le ht e.startTime e.endTime
    have h3 := ih (insertEdge_validTree ht e)
    rw [insertEdges_cons, List.length_cons, Nat.add_one_mul]
    dsimp only
    omega

/-- Visit-count bound for `insertEdges`: each inserted edge visits at most
`4 * tree.height + 1` nodes. -/
theorem insertEdges_visits_le {n a b : ℕ} {tree : TimeTree n} (ht : ValidTree a b tree)
    (edges : List (TimedEdge n)) :
    (insertEdges edges tree).visits ≤ edges.length * (4 * tree.height + 1) := by
  induction edges generalizing tree with
  | nil => simp
  | cons e es ih =>
    have h1 := insertEdge_visits_le ht e
    have h2 := ih (insertEdge_validTree ht e)
    have hht : (insertEdge e tree).tree.height = tree.height := by
      rw [(insertEdge_validTree ht e).height_eq_clog, ht.height_eq_clog]
    rw [hht] at h2
    rw [insertEdges_cons, List.length_cons, Nat.add_one_mul]
    dsimp only
    omega

private theorem pathEdges_insertEdges_perm_aux {n a b : ℕ} (edges : List (TimedEdge n))
    {tree : TimeTree n} (ht : ValidTree a b tree) {t : ℕ} (ha : a ≤ t) (hb : t < b) :
    (pathEdges (insertEdges edges tree).tree t).Perm (activeEdges edges t ++ pathEdges tree t) := by
  induction edges generalizing tree with
  | nil => simp
  | cons e es ih =>
    have hrest := ih (insertEdge_validTree ht e)
    have hstep := pathEdges_insertEdge_perm ht e ha hb
    have hcomb := hrest.trans (hstep.append_left (activeEdges es t))
    simp only [insertEdges_cons]
    cases hact : e.activeAt t
    · simpa only [activeEdges_cons, hact, Bool.false_eq_true, ↓reduceIte] using hcomb
    · simp only [activeEdges_cons, hact, ↓reduceIte, List.cons_append] at hcomb ⊢
      exact hcomb.trans List.perm_middle

/-- Exact multiset (`List.Perm`) correspondence between root-to-leaf stored edges at time `t < T`
after inserting `edges` into `emptyTree n T` and `activeEdges edges t`. -/
theorem pathEdges_insertEdges_perm {n T : ℕ} (edges : List (TimedEdge n)) {t : ℕ} (ht : t < T) :
    (pathEdges (insertEdges edges (emptyTree n T)).tree t).Perm (activeEdges edges t) := by
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
  simpa only [pathEdges_emptyTree, List.append_nil] using
    pathEdges_insertEdges_perm_aux edges (validTree_emptyTree n hT) (Nat.zero_le t) ht

/-! ### Index-preserving query bucketing -/

/-- Result of bucketing connectivity queries by timestamp, pairing the bucket array with the exact
number of bucket-insertion steps executed. -/
@[ext]
structure BucketResult (n Q : ℕ) where
  /-- Timestamp-indexed array of query buckets. -/
  buckets : Array (List (IndexedQuery n Q))
  /-- Number of query bucket-insertion steps executed. -/
  steps : ℕ
  deriving DecidableEq, Repr

private def bucketQueriesFin {n T Q : ℕ} (init : BucketResult n Q) :
    (k : ℕ) → (Fin k → Fin Q × ConnectivityQuery n T) → BucketResult n Q :=
  fun k g =>
    Fin.foldl k
      (fun res i =>
        let p := g i
        let t := p.2.time.val
        let iq : IndexedQuery n Q := { idx := p.1, u := p.2.u, v := p.2.v }
        { buckets := res.buckets.setIfInBounds t (iq :: res.buckets.getD t [])
          steps := res.steps + 1 })
      init

/-- Group `queries` into an array of `T` timestamp buckets in `O(T + Q)` time while preserving each
query's original position `idx : Fin queries.length` and tracking exact bucket-insertion steps. -/
@[expose] def bucketQueries {n T : ℕ} (queries : List (ConnectivityQuery n T)) :
    BucketResult n queries.length :=
  let qArr := queries.toArray
  Fin.foldl queries.length
    (fun (res : BucketResult n queries.length) (i : Fin queries.length) =>
      let cq := qArr[i.val]'(by rw [List.size_toArray]; exact i.isLt)
      let t := cq.time.val
      let iq : IndexedQuery n queries.length := { idx := i, u := cq.u, v := cq.v }
      { buckets := res.buckets.setIfInBounds t (iq :: res.buckets.getD t [])
        steps := res.steps + 1 })
    { buckets := Array.replicate T [], steps := 0 }

private theorem bucketQueries_eq_fin {n T : ℕ} (queries : List (ConnectivityQuery n T)) :
    bucketQueries queries =
      bucketQueriesFin { buckets := Array.replicate T [], steps := 0 } queries.length
        (fun i => (i, queries.toArray[i.val]'(by rw [List.size_toArray]; exact i.isLt))) :=
  rfl

private theorem bucketQueriesFin_succ {n T Q : ℕ} (init : BucketResult n Q) (k : ℕ)
    (g : Fin (k + 1) → Fin Q × ConnectivityQuery n T) :
    bucketQueriesFin init (k + 1) g =
      let prev := bucketQueriesFin init k (fun i => g i.castSucc)
      let p := g (Fin.last k)
      let iq : IndexedQuery n Q := { idx := p.1, u := p.2.u, v := p.2.v }
      { buckets := prev.buckets.setIfInBounds p.2.time.val (iq :: prev.buckets.getD p.2.time.val [])
        steps := prev.steps + 1 } :=
  Fin.foldl_succ_last _ init

private theorem size_bucketQueriesFin {n T Q : ℕ} (init : BucketResult n Q) :
    ∀ (k : ℕ) (g : Fin k → Fin Q × ConnectivityQuery n T),
      (bucketQueriesFin init k g).buckets.size = init.buckets.size
  | 0, _ => by simp [bucketQueriesFin]
  | k + 1, g => by
    rw [bucketQueriesFin_succ]
    simp only [Array.size_setIfInBounds]
    exact size_bucketQueriesFin init k (fun i => g i.castSucc)

/-- `(bucketQueries queries).buckets` always has size `T`. -/
@[simp, scoped grind =] theorem size_bucketQueries {n T : ℕ}
    (queries : List (ConnectivityQuery n T)) :
    (bucketQueries queries).buckets.size = T := by
  rw [bucketQueries_eq_fin, size_bucketQueriesFin, Array.size_replicate]

private theorem steps_bucketQueriesFin {n T Q : ℕ} (init : BucketResult n Q) :
    ∀ (k : ℕ) (g : Fin k → Fin Q × ConnectivityQuery n T),
      (bucketQueriesFin init k g).steps = init.steps + k
  | 0, _ => by simp [bucketQueriesFin]
  | k + 1, g => by
    rw [bucketQueriesFin_succ]
    have ih := steps_bucketQueriesFin init k (fun i => g i.castSucc)
    dsimp only
    omega

/-- `bucketQueries queries` executes exactly `queries.length` bucket-insertion steps. -/
@[simp, scoped grind =] theorem steps_bucketQueries {n T : ℕ}
    (queries : List (ConnectivityQuery n T)) :
    (bucketQueries queries).steps = queries.length := by
  rw [bucketQueries_eq_fin, steps_bucketQueriesFin, Nat.zero_add]

private theorem mem_bucketQueriesFin_iff {n T Q : ℕ} (init : BucketResult n Q) :
    ∀ (k : ℕ) (g : Fin k → Fin Q × ConnectivityQuery n T)
      {t : ℕ} (ht : t < init.buckets.size) (q : IndexedQuery n Q),
      q ∈ (bucketQueriesFin init k g).buckets[t]'(by rw [size_bucketQueriesFin]; exact ht) ↔
        q ∈ init.buckets[t] ∨
          ∃ i : Fin k, (g i).2.time.val = t ∧
            q = { idx := (g i).1, u := (g i).2.u, v := (g i).2.v }
  | 0, _, _, _, _ => by simp [bucketQueriesFin]
  | k + 1, g, t, ht, q => by
    have hprev_sz : t < (bucketQueriesFin init k (fun i => g i.castSucc)).buckets.size := by
      rw [size_bucketQueriesFin]; exact ht
    have ih := mem_bucketQueriesFin_iff init k (fun i => g i.castSucc) ht q
    simp only [bucketQueriesFin_succ]
    rw [Array.getElem_setIfInBounds hprev_sz]
    by_cases hct : (g (Fin.last k)).2.time.val = t
    · simp only [hct, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hprev_sz,
        Option.getD_some, List.mem_cons]
      rw [ih, Fin.exists_iff_castSucc]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with rfl | hinit | ⟨i, hti, hqi⟩
        · exact Or.inr (Or.inl ⟨hct, rfl⟩)
        · exact Or.inl hinit
        · exact Or.inr (Or.inr ⟨i, hti, hqi⟩)
      · rcases h with hinit | ⟨_, hql⟩ | ⟨i, hti, hqi⟩
        · exact Or.inr (Or.inl hinit)
        · exact Or.inl hql
        · exact Or.inr (Or.inr ⟨i, hti, hqi⟩)
    · simp only [hct, ↓reduceIte]
      rw [ih, Fin.exists_iff_castSucc]
      exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr (Or.inr h')),
        fun h => h.elim Or.inl (fun h' => h'.elim (fun hlast => absurd hlast.1 hct) Or.inr)⟩

/-- Exact characterization of query bucket membership: `q` appears in bucket `t` iff
`queries[q.idx]` has timestamp `t` and matching endpoints. -/
theorem mem_bucketQueries_iff {n T : ℕ} (queries : List (ConnectivityQuery n T))
    {t : ℕ} (ht : t < T) (q : IndexedQuery n queries.length) :
    q ∈ (bucketQueries queries).buckets[t]'(by rw [size_bucketQueries]; exact ht) ↔
      queries[q.idx].time.val = t ∧ q.u = queries[q.idx].u ∧ q.v = queries[q.idx].v := by
  have hrep : t < (Array.replicate T ([] : List (IndexedQuery n queries.length))).size := by
    simpa using ht
  have hgo := mem_bucketQueriesFin_iff { buckets := Array.replicate T [], steps := 0 }
    queries.length
    (fun i : Fin queries.length =>
      (i, queries.toArray[i.val]'(by rw [List.size_toArray]; exact i.isLt)))
    hrep q
  change q ∈ (bucketQueries queries).buckets[t]'(by rw [size_bucketQueries]; exact ht) ↔ _ at hgo
  simp only [Array.getElem_replicate, List.not_mem_nil, false_or, List.getElem_toArray] at hgo
  exact hgo.trans
    ⟨fun ⟨i, htime, hq⟩ => by subst hq; exact ⟨htime, rfl, rfl⟩,
     fun ⟨htime, hu, hv⟩ => ⟨q.idx, htime, IndexedQuery.ext rfl hu hv⟩⟩

private theorem sum_Ico_bucketQueriesFin {n T Q : ℕ} (init : BucketResult n Q)
    (hsz : init.buckets.size = T) :
    ∀ (k : ℕ) (g : Fin k → Fin Q × ConnectivityQuery n T),
      (∑ t ∈ Finset.Ico 0 T, ((bucketQueriesFin init k g).buckets.getD t []).length) =
        (∑ t ∈ Finset.Ico 0 T, (init.buckets.getD t []).length) + k
  | 0, _ => by simp [bucketQueriesFin]
  | k + 1, g => by
    set prev := bucketQueriesFin init k (fun i => g i.castSucc)
    have hprev_sz : prev.buckets.size = T := (size_bucketQueriesFin init k _).trans hsz
    have ih := sum_Ico_bucketQueriesFin init hsz k (fun i => g i.castSucc)
    set p := g (Fin.last k)
    set iq₀ : IndexedQuery n Q := { idx := p.1, u := p.2.u, v := p.2.v }
    set acc' := prev.buckets.setIfInBounds p.2.time.val (iq₀ :: prev.buckets.getD p.2.time.val [])
    have hsz' : acc'.size = T := by simp [acc', hprev_sz]
    have hstep : ∀ t ∈ Finset.Ico 0 T,
        (acc'.getD t []).length =
          (prev.buckets.getD t []).length + if t = p.2.time.val then 1 else 0 := by
      intro t ht
      have hta0 : t < prev.buckets.size := hprev_sz ▸ (Finset.mem_Ico.mp ht).2
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hsz' ▸ (Finset.mem_Ico.mp ht).2),
        Option.getD_some, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hta0,
        Option.getD_some, Array.getElem_setIfInBounds hta0]
      by_cases hEq : p.2.time.val = t
      · subst hEq
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hta0]
      · simp [hEq, Ne.symm hEq]
    have hsum :
        (∑ t ∈ Finset.Ico 0 T, ((bucketQueriesFin init (k + 1) g).buckets.getD t []).length) =
          ∑ t ∈ Finset.Ico 0 T, (acc'.getD t []).length := by
      simp only [bucketQueriesFin_succ]
      rfl
    rw [hsum, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hmem : p.2.time.val ∈ Finset.Ico 0 T := Finset.mem_Ico.mpr ⟨Nat.zero_le _, p.2.time.isLt⟩
    simp only [hmem, ↓reduceIte]
    dsimp only [prev] at ih ⊢
    omega

private theorem sum_Ico_bucketQueries {n T : ℕ} (queries : List (ConnectivityQuery n T)) :
    (∑ t ∈ Finset.Ico 0 T, ((bucketQueries queries).buckets.getD t []).length) =
      queries.length := by
  rw [bucketQueries_eq_fin, sum_Ico_bucketQueriesFin _ (by simp)]
  have hzero : ∀ t ∈ Finset.Ico 0 T,
      ((Array.replicate T ([] : List (IndexedQuery n queries.length))).getD t []).length = 0 := by
    intro t ht
    have hrep : t < (Array.replicate T ([] : List (IndexedQuery n queries.length))).size := by
      simpa using (Finset.mem_Ico.mp ht).2
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hrep]
  rw [Finset.sum_eq_zero hzero, Nat.zero_add]

/-- Sum of bucket lengths over `Fin T` equals `queries.length`. -/
theorem sum_length_bucketQueries {n T : ℕ} (queries : List (ConnectivityQuery n T)) :
    (∑ t : Fin T,
      ((bucketQueries queries).buckets[t.val]'(by rw [size_bucketQueries]; exact t.isLt)).length) =
      queries.length := by
  trans (∑ t ∈ Finset.Ico 0 T, ((bucketQueries queries).buckets.getD t []).length)
  · rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Array.getD_eq_getD_getElem?]
  · exact sum_Ico_bucketQueries queries

/-! ### Separated operation counters, DFS rollback traversal, and top-level solver -/

/-- Disjoint-set forest operation counters for offline dynamic connectivity (strictly separated from
initialization and time-tree traversal overhead). -/
@[ext]
structure ForestStats where
  /-- Total `RollbackUnionFind.union` calls issued across all stored interval edges. -/
  unions : ℕ
  /-- Total read-only `RollbackUnionFind.same` connectivity queries answered. -/
  queries : ℕ
  /-- Total single-link `RollbackUnionFind.undoOne` steps executed during rollbacks. -/
  undos : ℕ
  /-- Total parent-pointer inspections across all `union` and `same` calls. -/
  parentInspections : ℕ
  deriving DecidableEq, Repr

/-- Zero forest-operation statistics. -/
@[expose] def ForestStats.zero : ForestStats :=
  { unions := 0, queries := 0, undos := 0, parentInspections := 0 }

/-- Initialization, interval-tree construction/insertion, query-bucketing, and DFS-traversal
overhead counters (reported separately from `ForestStats`). -/
@[ext]
structure OverheadStats where
  /-- Vertices initialized in `RollbackUnionFind.init n` (`0` when `T = 0`, else `n`). -/
  verticesInit : ℕ
  /-- Number of timestamp buckets initialized for `[0, T)`. -/
  timeSlotsInit : ℕ
  /-- Number of nodes built in `emptyTree n T` (`0` when `T = 0`, else `2 * T - 1`). -/
  treeNodesBuilt : ℕ
  /-- Total tree nodes visited while inserting edge lifetimes into `TimeTree`. -/
  intervalVisitSteps : ℕ
  /-- Number of query bucket-insertion steps executed by `bucketQueries` (`0` when `T = 0`). -/
  queryBucketSteps : ℕ
  /-- Number of tree nodes visited during the DFS rollback traversal. -/
  dfsNodesVisited : ℕ
  deriving DecidableEq, Repr

private def answerBucketGo {n Q : ℕ} (s : RollbackUnionFind.State n)
    (qs : List (IndexedQuery n Q)) (ans : Array Bool) (pi : ℕ) : Array Bool × ℕ :=
  qs.foldl
    (fun (acc : Array Bool × ℕ) (q : IndexedQuery n Q) =>
      let res := RollbackUnionFind.same s q.u q.v
      (acc.1.setIfInBounds q.idx.val res.answer, acc.2 + res.steps))
    (ans, pi)

private theorem size_answerBucketGo {n Q : ℕ} (s : RollbackUnionFind.State n)
    (qs : List (IndexedQuery n Q)) (ans : Array Bool) (pi : ℕ) :
    (answerBucketGo s qs ans pi).1.size = ans.size := by
  induction qs generalizing ans pi with
  | nil => rfl
  | cons q rest ih =>
    simpa only [answerBucketGo, List.foldl_cons, Array.size_setIfInBounds] using
      ih (ans.setIfInBounds q.idx.val (RollbackUnionFind.same s q.u q.v).answer)
        (pi + (RollbackUnionFind.same s q.u q.v).steps)

private theorem parentInspections_answerBucketGo_le {n Q : ℕ} (s : RollbackUnionFind.State n)
    (qs : List (IndexedQuery n Q)) (ans : Array Bool) (pi : ℕ) :
    (answerBucketGo s qs ans pi).2 ≤ pi + qs.length * (2 * (Nat.log 2 n + 1)) := by
  induction qs generalizing ans pi with
  | nil => simp [answerBucketGo]
  | cons q rest ih =>
    have h1 := RollbackUnionFind.same_steps_le s q.u q.v
    have h2 := ih (ans.setIfInBounds q.idx.val (RollbackUnionFind.same s q.u q.v).answer)
      (pi + (RollbackUnionFind.same s q.u q.v).steps)
    rw [answerBucketGo, List.foldl_cons, List.length_cons, Nat.add_one_mul]
    dsimp only [answerBucketGo] at h2 ⊢
    omega

private theorem answerBucketGo_getElem_of_not_mem {n Q : ℕ} (s : RollbackUnionFind.State n)
    (qs : List (IndexedQuery n Q)) (ans : Array Bool) (pi : ℕ) {j : ℕ} (hj : j < ans.size)
    (hnot : ∀ q ∈ qs, q.idx.val ≠ j) :
    (answerBucketGo s qs ans pi).1[j]'(by rw [size_answerBucketGo]; exact hj) = ans[j] := by
  induction qs generalizing ans pi with
  | nil => rfl
  | cons q rest ih =>
    have hne : q.idx.val ≠ j := hnot q (List.mem_cons_self ..)
    have hrest : ∀ q' ∈ rest, q'.idx.val ≠ j := fun q' hq' => hnot q' (List.mem_cons_of_mem _ hq')
    simpa only [answerBucketGo, List.foldl_cons] using
      (ih (ans.setIfInBounds q.idx.val (RollbackUnionFind.same s q.u q.v).answer)
        (pi + (RollbackUnionFind.same s q.u q.v).steps)
        (by rw [Array.size_setIfInBounds]; exact hj) hrest).trans
        (Array.getElem_setIfInBounds_ne hj hne)

private theorem answerBucketGo_getElem_of_mem {n Q : ℕ} {p : Partition n}
    {s : RollbackUnionFind.State n} (hr : RollbackUnionFind.Rep p s)
    (qs : List (IndexedQuery n Q)) (ans : Array Bool) (pi : ℕ) (hsz : ans.size = Q)
    {q : IndexedQuery n Q} (hq : q ∈ qs)
    (hagree : ∀ q' ∈ qs, q'.idx = q.idx → p.rel q'.u q'.v = p.rel q.u q.v) :
    (answerBucketGo s qs ans pi).1[q.idx.val]'(by
        rw [size_answerBucketGo, hsz]; exact q.idx.isLt) =
      p.rel q.u q.v := by
  induction qs generalizing ans pi q with
  | nil => simp at hq
  | cons q₀ rest ih =>
    simp only [answerBucketGo, List.foldl_cons]
    by_cases hex : ∃ q₁ ∈ rest, q₁.idx = q.idx
    · obtain ⟨q₁, hq₁, hidx⟩ := hex
      have hrel := hagree q₁ (List.mem_cons_of_mem _ hq₁) hidx
      have hres := ih (ans.setIfInBounds q₀.idx.val (RollbackUnionFind.same s q₀.u q₀.v).answer)
        (pi + (RollbackUnionFind.same s q₀.u q₀.v).steps)
        (by rw [Array.size_setIfInBounds, hsz]) hq₁ fun q' hq' h' => by
          rw [hagree q' (List.mem_cons_of_mem _ hq') (h'.trans hidx), hrel]
      simpa only [answerBucketGo, congrArg Fin.val hidx, hrel] using hres
    · have hnot : ∀ q₁ ∈ rest, q₁.idx.val ≠ q.idx.val := fun q₁ hq₁ hv => hex ⟨q₁, hq₁, Fin.ext hv⟩
      obtain rfl : q₀ = q :=
        ((List.mem_cons.mp hq).resolve_right (fun hmem => hex ⟨q, hmem, rfl⟩)).symm
      have hj : q₀.idx.val < (ans.setIfInBounds q₀.idx.val
          (RollbackUnionFind.same s q₀.u q₀.v).answer).size := by
        rw [Array.size_setIfInBounds, hsz]
        exact q₀.idx.isLt
      have htail := answerBucketGo_getElem_of_not_mem s rest
        (ans.setIfInBounds q₀.idx.val (RollbackUnionFind.same s q₀.u q₀.v).answer)
        (pi + (RollbackUnionFind.same s q₀.u q₀.v).steps) hj hnot
      exact (htail.trans (Array.getElem_setIfInBounds_self hj)).trans
        (RollbackUnionFind.same_answer_eq hr q₀.u q₀.v)

/-- Result of running the rollback DFS over a `TimeTree` subtree. -/
@[ext]
structure DfsResult (n : ℕ) where
  /-- Rollback union-find state after leaving the subtree (restored to entry state). -/
  state : RollbackUnionFind.State n
  /-- Updated answer array. -/
  answers : Array Bool
  /-- Accumulated disjoint-set forest operations within the subtree. -/
  forestStats : ForestStats
  /-- Number of `TimeTree` nodes visited in the subtree. -/
  dfsNodesVisited : ℕ

/-- Depth-first traversal over `tree` using rollback union-find: saves a mark on entry, applies the
node's stored edges, answers leaf queries or recurses on both children, and rolls back to the
saved mark on exit. -/
@[expose] def dfs {n Q : ℕ} (buckets : Array (List (IndexedQuery n Q))) :
    TimeTree n → RollbackUnionFind.State n → Array Bool → DfsResult n
  | .leaf t es, s, ans =>
    let m := s.mark
    let app := RollbackUnionFind.applyEdges s (es.map TimedEdge.endpoints)
    let s₁ := app.state
    let pi₀ := app.parentInspections
    let qs := buckets.getD t []
    let leafRes := qs.foldl
      (fun (acc : Array Bool × ℕ) (q : IndexedQuery n Q) =>
        let res := RollbackUnionFind.same s₁ q.u q.v
        (acc.1.setIfInBounds q.idx.val res.answer, acc.2 + res.steps))
      (ans, 0)
    let rb := RollbackUnionFind.rollbackTo s₁ m
    { state := rb.state, answers := leafRes.1, dfsNodesVisited := 1
      forestStats :=
        { unions := es.length, queries := qs.length, undos := rb.undos
          parentInspections := pi₀ + leafRes.2 } }
  | .node _ _ es left right, s, ans =>
    let m := s.mark
    let app := RollbackUnionFind.applyEdges s (es.map TimedEdge.endpoints)
    let pi₀ := app.parentInspections
    let rl := dfs buckets left app.state ans
    let rr := dfs buckets right rl.state rl.answers
    let rb := RollbackUnionFind.rollbackTo rr.state m
    { state := rb.state, answers := rr.answers
      dfsNodesVisited := 1 + rl.dfsNodesVisited + rr.dfsNodesVisited
      forestStats :=
        { unions := es.length + rl.forestStats.unions + rr.forestStats.unions
          queries := rl.forestStats.queries + rr.forestStats.queries
          undos := rl.forestStats.undos + rr.forestStats.undos + rb.undos
          parentInspections :=
            pi₀ + rl.forestStats.parentInspections +
              rr.forestStats.parentInspections } }

/-- `dfs` restores the exact entry `RollbackUnionFind.State` on exit. -/
@[simp, scoped grind =] theorem dfs_state_eq {n Q : ℕ} (buckets : Array (List (IndexedQuery n Q)))
    (tree : TimeTree n) (s : RollbackUnionFind.State n) (ans : Array Bool) :
    (dfs buckets tree s ans).state = s := by
  induction tree generalizing s ans with
  | leaf _ _ => simp [dfs]
  | node _ _ es _ _ ihl ihr =>
    simp only [dfs]
    rw [ihl, ihr]
    exact RollbackUnionFind.rollbackTo_applyEdges s (es.map TimedEdge.endpoints)

/-- `dfs` preserves the size of the answer array. -/
@[simp, scoped grind =] theorem dfs_answers_size {n Q : ℕ}
    (buckets : Array (List (IndexedQuery n Q))) (tree : TimeTree n)
    (s : RollbackUnionFind.State n) (ans : Array Bool) :
    (dfs buckets tree s ans).answers.size = ans.size := by
  induction tree generalizing s ans with
  | leaf _ _ => exact size_answerBucketGo _ _ ans 0
  | node _ _ _ _ _ ihl ihr => simp [dfs, ihl, ihr]

/-- `dfs` visits every node of `tree` exactly once. -/
@[simp, scoped grind =] theorem dfs_nodesVisited_eq {n Q : ℕ}
    (buckets : Array (List (IndexedQuery n Q))) (tree : TimeTree n)
    (s : RollbackUnionFind.State n) (ans : Array Bool) :
    (dfs buckets tree s ans).dfsNodesVisited = tree.nodeCount := by
  induction tree generalizing s ans with
  | leaf _ _ => rfl
  | node _ _ _ _ _ ihl ihr => simp [dfs, ihl, ihr]

/-- `dfs` issues exactly `tree.totalStoredEdges` `union` calls. -/
@[simp, scoped grind =] theorem dfs_unions_eq {n Q : ℕ}
    (buckets : Array (List (IndexedQuery n Q))) (tree : TimeTree n)
    (s : RollbackUnionFind.State n) (ans : Array Bool) :
    (dfs buckets tree s ans).forestStats.unions = tree.totalStoredEdges := by
  induction tree generalizing s ans with
  | leaf _ _ => rfl
  | node _ _ _ _ _ ihl ihr => simp [dfs, ihl, ihr]

/-- `dfs` executes at most `tree.totalStoredEdges` single-link undo steps. -/
theorem dfs_undos_le {n Q : ℕ} (buckets : Array (List (IndexedQuery n Q)))
    (tree : TimeTree n) (s : RollbackUnionFind.State n) (ans : Array Bool) :
    (dfs buckets tree s ans).forestStats.undos ≤ tree.totalStoredEdges := by
  induction tree generalizing s ans with
  | leaf _ es =>
    simp only [dfs, TimeTree.totalStoredEdges_leaf]
    have h := RollbackUnionFind.rollbackTo_applyEdges_undos_le s (es.map TimedEdge.endpoints)
    simpa only [List.length_map] using h
  | node _ _ es left right ihl ihr =>
    simp only [dfs, TimeTree.totalStoredEdges_node]
    rw [dfs_state_eq, dfs_state_eq]
    have h1 := ihl (RollbackUnionFind.applyEdges s (es.map TimedEdge.endpoints)).state ans
    have h2 := ihr (RollbackUnionFind.applyEdges s (es.map TimedEdge.endpoints)).state
      (dfs buckets left
        (RollbackUnionFind.applyEdges s (es.map TimedEdge.endpoints)).state ans).answers
    have h3 := RollbackUnionFind.rollbackTo_applyEdges_undos_le s (es.map TimedEdge.endpoints)
    rw [List.length_map] at h3
    omega

/-- `dfs` over a valid tree on `[a, b)` answers exactly the sum of bucket lengths over `[a, b)`. -/
theorem dfs_queries_eq {n Q a b : ℕ} (buckets : Array (List (IndexedQuery n Q)))
    {tree : TimeTree n} (ht : ValidTree a b tree)
    (s : RollbackUnionFind.State n) (ans : Array Bool) :
    (dfs buckets tree s ans).forestStats.queries =
      ∑ t ∈ Finset.Ico a b, (buckets.getD t []).length := by
  induction ht generalizing s ans with
  | leaf _ _ => simp [dfs]
  | @node a b hab _ _ _ _ _ ihl ihr =>
    simp only [dfs]
    rw [ihl, ihr, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a ((a + b) / 2) b),
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]

/-- Parent-inspection bound for `dfs`: every `union` and `same` inspects at most
`2 * (Nat.log 2 n + 1)` parent pointers. -/
theorem dfs_parentInspections_le {n Q : ℕ} (buckets : Array (List (IndexedQuery n Q)))
    (tree : TimeTree n) (s : RollbackUnionFind.State n) (ans : Array Bool) :
    (dfs buckets tree s ans).forestStats.parentInspections ≤
      ((dfs buckets tree s ans).forestStats.unions +
        (dfs buckets tree s ans).forestStats.queries) * (2 * (Nat.log 2 n + 1)) := by
  induction tree generalizing s ans with
  | leaf t es =>
    simp only [dfs]
    have h1 := RollbackUnionFind.applyEdges_parentInspections_le s (es.map TimedEdge.endpoints)
    rw [List.length_map] at h1
    have h2 := parentInspections_answerBucketGo_le
      (RollbackUnionFind.applyEdges s (es.map TimedEdge.endpoints)).state (buckets.getD t []) ans 0
    rw [Nat.zero_add] at h2
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 h2
  | node _ _ es left right ihl ihr =>
    simp only [dfs]
    set app := RollbackUnionFind.applyEdges s (es.map TimedEdge.endpoints)
    set rl := dfs buckets left app.state ans
    set rr := dfs buckets right rl.state rl.answers
    have h0 : app.parentInspections ≤ es.length * (2 * (Nat.log 2 n + 1)) := by
      simpa only [List.length_map] using
        RollbackUnionFind.applyEdges_parentInspections_le s (es.map TimedEdge.endpoints)
    have h1 : rl.forestStats.parentInspections ≤
        (rl.forestStats.unions + rl.forestStats.queries) * (2 * (Nat.log 2 n + 1)) :=
      ihl app.state ans
    have h2 : rr.forestStats.parentInspections ≤
        (rr.forestStats.unions + rr.forestStats.queries) * (2 * (Nat.log 2 n + 1)) :=
      ihr rl.state rl.answers
    rw [show es.length + rl.forestStats.unions + rr.forestStats.unions +
        (rl.forestStats.queries + rr.forestStats.queries) =
      es.length + (rl.forestStats.unions + rl.forestStats.queries) +
        (rr.forestStats.unions + rr.forestStats.queries) by omega, Nat.add_mul, Nat.add_mul]
    omega

private theorem applyEdges_rep_toWeightedEdge {n : ℕ} {p : Partition n}
    {s : RollbackUnionFind.State n} (hr : RollbackUnionFind.Rep p s) (es : List (TimedEdge n)) :
    RollbackUnionFind.Rep (Kruskal.edgePartitionFrom p (es.map TimedEdge.toWeightedEdge))
      (RollbackUnionFind.applyEdges s (es.map TimedEdge.endpoints)).state := by
  have heq : Kruskal.edgePartitionFrom p (es.map TimedEdge.toWeightedEdge) =
      (es.map TimedEdge.endpoints).foldl (fun acc e => acc.merge e.1 e.2) p := by
    simp [Kruskal.edgePartitionFrom, List.foldl_map, TimedEdge.toWeightedEdge, TimedEdge.endpoints]
  rw [heq]
  exact RollbackUnionFind.applyEdges_rep hr (es.map TimedEdge.endpoints)

private theorem bucketQueries_idx_ne_of_outside {n T a b : ℕ}
    (queries : List (ConnectivityQuery n T)) (i : Fin queries.length)
    (hout : ¬(a ≤ queries[i].time.val ∧ queries[i].time.val < b)) :
    ∀ t, a ≤ t → t < b → ∀ q ∈ (bucketQueries queries).buckets.getD t [], q.idx.val ≠ i.val := by
  intro t ht1 ht2 q hq hv
  rcases q with ⟨idx', u', v'⟩
  have hqi : idx' = i := Fin.ext hv
  subst hqi
  by_cases htT : t < T
  · have htSz : t < (bucketQueries queries).buckets.size := by rw [size_bucketQueries]; exact htT
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem htSz, Option.getD_some] at hq
    have hqt : queries[idx'].time.val = t :=
      ((mem_bucketQueries_iff queries htT ⟨idx', u', v'⟩).mp hq).1
    exact hout ⟨hqt ▸ ht1, hqt ▸ ht2⟩
  · have htGe : (bucketQueries queries).buckets.size ≤ t := by rw [size_bucketQueries]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none htGe, Option.getD_none] at hq
    cases hq

private theorem dfs_answers_outside {n Q a b : ℕ} (buckets : Array (List (IndexedQuery n Q)))
    {tree : TimeTree n} (ht : ValidTree a b tree)
    (s : RollbackUnionFind.State n) (ans : Array Bool) {j : ℕ} (hj : j < ans.size)
    (hnot : ∀ t, a ≤ t → t < b → ∀ q ∈ buckets.getD t [], q.idx.val ≠ j) :
    (dfs buckets tree s ans).answers[j]'(by rw [dfs_answers_size]; exact hj) = ans[j] := by
  induction ht generalizing s ans with
  | leaf a _ =>
    exact answerBucketGo_getElem_of_not_mem _ _ ans 0 hj (hnot a le_rfl (by omega))
  | @node a b hab _ _ _ _ _ ihl ihr =>
    simp only [dfs]
    rw [ihr _ _ (by rw [dfs_answers_size]; exact hj) (fun t h1 h2 => hnot t (by omega) h2)]
    exact ihl _ _ hj (fun t h1 h2 => hnot t h1 (by omega))

private theorem dfs_answers_inside {n T a b : ℕ} (queries : List (ConnectivityQuery n T))
    {tree : TimeTree n} (ht : ValidTree a b tree)
    {p : Partition n} {s : RollbackUnionFind.State n} (hr : RollbackUnionFind.Rep p s)
    (ans : Array Bool) (hsz : ans.size = queries.length)
    (i : Fin queries.length) (ha : a ≤ queries[i].time.val) (hb : queries[i].time.val < b) :
    (dfs (bucketQueries queries).buckets tree s ans).answers[i.val]'(by
        rw [dfs_answers_size, hsz]; exact i.isLt) =
      (Kruskal.edgePartitionFrom p
        ((pathEdges tree queries[i].time.val).map TimedEdge.toWeightedEdge)).rel
        queries[i].u queries[i].v := by
  induction ht generalizing p s ans with
  | leaf a es =>
    have hta : queries[i].time.val = a := by omega
    have haLt : a < T := hta ▸ queries[i].time.isLt
    have haT : a < (bucketQueries queries).buckets.size := by rw [size_bucketQueries]; exact haLt
    have hget :
        (bucketQueries queries).buckets.getD a [] = (bucketQueries queries).buckets[a]'haT := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem haT]
    let iq : IndexedQuery n queries.length := { idx := i, u := queries[i].u, v := queries[i].v }
    have hmem : iq ∈ (bucketQueries queries).buckets[a]'haT :=
      (mem_bucketQueries_iff queries haLt iq).mpr ⟨hta, rfl, rfl⟩
    simp only [dfs, pathEdges_leaf, hget]
    refine answerBucketGo_getElem_of_mem (applyEdges_rep_toWeightedEdge hr es) _ ans 0 hsz hmem ?_
    rintro ⟨idx', u', v'⟩ hq' hidx
    obtain ⟨_, hu', hv'⟩ := (mem_bucketQueries_iff queries haLt ⟨idx', u', v'⟩).mp hq'
    dsimp only at hidx hu' hv'
    subst hidx
    rw [hu', hv']
  | @node a b hab es left right _ hright ihl ihr =>
    have hr' := applyEdges_rep_toWeightedEdge hr es
    simp only [dfs, pathEdges_node, List.map_append, Kruskal.edgePartitionFrom_append]
    by_cases htm : queries[i].time.val < (a + b) / 2
    · simp only [htm, ↓reduceIte]
      have hnotR := bucketQueries_idx_ne_of_outside (a := (a + b) / 2) (b := b) queries i (by omega)
      rw [dfs_answers_outside _ hright _ _ (by rw [dfs_answers_size, hsz]; exact i.isLt) hnotR]
      exact ihl hr' ans hsz ha htm
    · simp only [htm, ↓reduceIte]
      have hr'' : RollbackUnionFind.Rep
          (Kruskal.edgePartitionFrom p (es.map TimedEdge.toWeightedEdge))
          (dfs (bucketQueries queries).buckets left
            (RollbackUnionFind.applyEdges s (es.map TimedEdge.endpoints)).state ans).state :=
        (dfs_state_eq (bucketQueries queries).buckets left _ ans).symm ▸ hr'
      exact ihr hr'' _ (by rw [dfs_answers_size, hsz]) (by omega) hb

/-- Five-part DFS rollback traversal specification on a valid tree over `[a, b)`:
1. Exact restoration of the entry `RollbackUnionFind.State` (`res.state = s`);
2. Preservation of `ans.size` and every entry whose query timestamp lies outside `[a, b)`;
3. Exact agreement with `Kruskal.edgePartitionFrom` along `pathEdges` for every query in `[a, b)`;
4. Exact `ForestStats` accounting (`unions`, `undos`, `queries`, and `parentInspections`);
5. Exact `dfsNodesVisited = tree.nodeCount`. -/
theorem dfs_spec {n T a b : ℕ} (queries : List (ConnectivityQuery n T))
    {tree : TimeTree n} (ht : ValidTree a b tree)
    {p : Partition n} {s : RollbackUnionFind.State n} (hr : RollbackUnionFind.Rep p s)
    (ans : Array Bool) (hsz : ans.size = queries.length) :
    let res := dfs (bucketQueries queries).buckets tree s ans
    res.state = s ∧
    res.answers.size = queries.length ∧
    (∀ i : Fin queries.length, ¬(a ≤ queries[i].time.val ∧ queries[i].time.val < b) →
      res.answers[i.val]'(by rw [dfs_answers_size, hsz]; exact i.isLt) =
        ans[i.val]'(by rw [hsz]; exact i.isLt)) ∧
    (∀ i : Fin queries.length, a ≤ queries[i].time.val → queries[i].time.val < b →
      res.answers[i.val]'(by rw [dfs_answers_size, hsz]; exact i.isLt) =
        (Kruskal.edgePartitionFrom p
          ((pathEdges tree queries[i].time.val).map TimedEdge.toWeightedEdge)).rel
          queries[i].u queries[i].v) ∧
    (res.forestStats.unions = tree.totalStoredEdges ∧
      res.forestStats.undos ≤ tree.totalStoredEdges ∧
      res.forestStats.queries =
        ∑ t ∈ Finset.Ico a b, ((bucketQueries queries).buckets.getD t []).length ∧
      res.forestStats.parentInspections ≤
        (res.forestStats.unions + res.forestStats.queries) * (2 * (Nat.log 2 n + 1))) ∧
    res.dfsNodesVisited = tree.nodeCount :=
  ⟨dfs_state_eq _ tree s ans, (dfs_answers_size _ tree s ans).trans hsz,
    fun i hout => dfs_answers_outside _ ht s ans (by rw [hsz]; exact i.isLt)
      (bucketQueries_idx_ne_of_outside queries i hout),
    fun i ha hb => dfs_answers_inside queries ht hr ans hsz i ha hb,
    ⟨dfs_unions_eq _ tree s ans, dfs_undos_le _ tree s ans, dfs_queries_eq _ ht s ans,
      dfs_parentInspections_le _ tree s ans⟩,
    dfs_nodesVisited_eq _ tree s ans⟩

/-- Output of the offline dynamic connectivity solver, returning Boolean answers in original query
order together with separated `ForestStats` and `OverheadStats`. -/
@[ext]
structure SolveResult where
  /-- Boolean connectivity answers aligned index-for-index with the input `queries` list. -/
  answers : List Bool
  /-- Disjoint-set forest operation counts (`unions`, `queries`, `undos`, `parentInspections`). -/
  forestStats : ForestStats
  /-- Initialization, interval-tree, bucketing, and DFS-traversal overhead counts. -/
  overheadStats : OverheadStats
  deriving DecidableEq, Repr

/-- Solve all offline dynamic connectivity `queries` over vertex set `Fin n`, time horizon
`[0, T)`, and timed edge list `edges` using a midpoint-split time interval tree and rollback
union-find. -/
@[expose] def solve (n T : ℕ) (edges : List (TimedEdge n))
    (queries : List (ConnectivityQuery n T)) : SolveResult :=
  if T = 0 then
    { answers := [], forestStats := ForestStats.zero
      overheadStats :=
        { verticesInit := 0, timeSlotsInit := 0, treeNodesBuilt := 0
          intervalVisitSteps := 0, queryBucketSteps := 0, dfsNodesVisited := 0 } }
  else
    let initTree := emptyTree n T
    let ins := insertEdges edges initTree
    let bq := bucketQueries queries
    let res := dfs bq.buckets ins.tree (RollbackUnionFind.init n)
      (Array.replicate queries.length false)
    { answers := res.answers.toList, forestStats := res.forestStats
      overheadStats :=
        { verticesInit := n, timeSlotsInit := T, treeNodesBuilt := initTree.nodeCount
          intervalVisitSteps := ins.visits, queryBucketSteps := bq.steps
          dfsNodesVisited := res.dfsNodesVisited } }

private theorem queries_eq_nil_of_zero {n : ℕ} (queries : List (ConnectivityQuery n 0)) :
    queries = [] := by
  cases queries with
  | nil => rfl
  | cons q _ => exact Fin.elim0 q.time

/-- `solve` returns exactly one answer per input query. -/
@[simp, scoped grind =]
theorem solve_answers_length (n T : ℕ) (edges : List (TimedEdge n))
    (queries : List (ConnectivityQuery n T)) :
    (solve n T edges queries).answers.length = queries.length := by
  unfold solve
  split_ifs with hT
  · subst hT
    rw [queries_eq_nil_of_zero queries]
    rfl
  · simp

/-- Exact correctness of offline dynamic connectivity: for every query index `i < queries.length`,
`(solve n T edges queries).answers[i] = true` iff `queries[i].u` and `queries[i].v` are reachable
in `activeGraph edges queries[i].time.val`. -/
theorem solve_answers_getElem_eq_true_iff (n T : ℕ) (edges : List (TimedEdge n))
    (queries : List (ConnectivityQuery n T)) (i : ℕ) (hi : i < queries.length) :
    (solve n T edges queries).answers[i]'(by rw [solve_answers_length]; exact hi) = true ↔
      (activeGraph edges queries[i].time.val).Reachable queries[i].u queries[i].v := by
  by_cases hT : T = 0
  · subst hT
    rw [queries_eq_nil_of_zero queries] at hi
    cases hi
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have htree : ValidTree 0 T (insertEdges edges (emptyTree n T)).tree :=
      insertEdges_validTree (validTree_emptyTree n hTpos) edges
    obtain ⟨_, _, _, hinside, _⟩ := dfs_spec queries htree (RollbackUnionFind.rep_init n)
      (Array.replicate queries.length false) (by simp)
    have hans := hinside ⟨i, hi⟩ (Nat.zero_le _) queries[i].time.isLt
    simp only [Fin.getElem_fin] at hans
    have hperm : ((pathEdges (insertEdges edges (emptyTree n T)).tree
        queries[i].time.val).map TimedEdge.toWeightedEdge).Perm
        ((activeEdges edges queries[i].time.val).map TimedEdge.toWeightedEdge) :=
      (pathEdges_insertEdges_perm edges queries[i].time.isLt).map TimedEdge.toWeightedEdge
    have hpart := Kruskal.Perm.edgePartition_eq hperm
    simp only [solve, hT, ↓reduceIte, Array.getElem_toList]
    rw [hans]
    change (Kruskal.edgePartition _).rel queries[i].u queries[i].v = true ↔ _
    rw [hpart, activeGraph, Kruskal.rel_edgePartition_iff_reachable]

/-- Separated disjoint-set forest operation bounds for `solve`: at most
`edges.length * (2 * Nat.log 2 T + 2)` unions, at most `unions` undos, exact query count
`queries.length`, total forest operations at most
`2 * edges.length * (2 * Nat.log 2 T + 2) + queries.length`, and at most
`2 * (unions + queries) * (Nat.log 2 n + 1)` parent-pointer inspections. -/
theorem solve_forestStats_bounds (n T : ℕ) (edges : List (TimedEdge n))
    (queries : List (ConnectivityQuery n T)) :
    let fs := (solve n T edges queries).forestStats
    fs.unions ≤ edges.length * (2 * Nat.log 2 T + 2) ∧
    fs.undos ≤ fs.unions ∧
    fs.queries = queries.length ∧
    fs.unions + fs.queries + fs.undos ≤
      2 * edges.length * (2 * Nat.log 2 T + 2) + queries.length ∧
    fs.parentInspections ≤ 2 * (fs.unions + fs.queries) * (Nat.log 2 n + 1) := by
  by_cases hT : T = 0
  · subst hT
    obtain rfl := queries_eq_nil_of_zero queries
    simp [solve, ForestStats.zero]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have htree0 := validTree_emptyTree n hTpos
    obtain ⟨_, _, _, _, ⟨hunions, hundos, hqueries, hinsp⟩, _⟩ :=
      dfs_spec queries (insertEdges_validTree htree0 edges)
        (RollbackUnionFind.rep_init n) (Array.replicate queries.length false) (by simp)
    have hstored : (insertEdges edges (emptyTree n T)).tree.totalStoredEdges ≤
        edges.length * (2 * Nat.log 2 T + 2) := by
      simpa using insertEdges_totalStoredEdges_le htree0 edges
    rw [sum_Ico_bucketQueries] at hqueries
    simp only [solve, hT, ↓reduceIte]
    set res := dfs (bucketQueries queries).buckets (insertEdges edges (emptyTree n T)).tree
      (RollbackUnionFind.init n) (Array.replicate queries.length false)
    have hcomm :
        (res.forestStats.unions + res.forestStats.queries) * (2 * (Nat.log 2 n + 1)) =
          2 * (res.forestStats.unions + res.forestStats.queries) * (Nat.log 2 n + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ 2]
    have h2 := Nat.mul_assoc 2 edges.length (2 * Nat.log 2 T + 2)
    exact ⟨hunions ▸ hstored, hunions ▸ hundos, hqueries, by omega, hcomm ▸ hinsp⟩

/-- Separated initialization, interval-tree, bucketing, and DFS-traversal overhead bounds for
`solve`. -/
theorem solve_overheadStats_bounds (n T : ℕ) (edges : List (TimedEdge n))
    (queries : List (ConnectivityQuery n T)) :
    let os := (solve n T edges queries).overheadStats
    os.verticesInit = (if T = 0 then 0 else n) ∧
    os.timeSlotsInit = T ∧
    os.queryBucketSteps = queries.length ∧
    os.treeNodesBuilt = (if T = 0 then 0 else 2 * T - 1) ∧
    os.dfsNodesVisited = (if T = 0 then 0 else 2 * T - 1) ∧
    os.intervalVisitSteps ≤ edges.length * (4 * Nat.log 2 T + 5) := by
  by_cases hT : T = 0
  · subst hT
    obtain rfl := queries_eq_nil_of_zero queries
    simp [solve]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have htree0 := validTree_emptyTree n hTpos
    have hvis := insertEdges_visits_le htree0 edges
    have hht := height_emptyTree n T
    have hclog : Nat.clog 2 T ≤ Nat.log 2 T + 1 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) T).le
    have hnc : (insertEdges edges (emptyTree n T)).tree.nodeCount = 2 * T - 1 := by
      simpa using (insertEdges_validTree htree0 edges).nodeCount_eq
    simp only [solve, hT, ↓reduceIte, dfs_nodesVisited_eq, hnc,
      nodeCount_emptyTree n hTpos, steps_bucketQueries, true_and]
    exact hvis.trans (Nat.mul_le_mul_left _ (by omega))

/-! ### Inline boundary witnesses -/

-- Empty time horizon (`T = 0`), empty vertex set (`n = 0`), and singleton (`T = 1`, `n = 1`).
private example :
    (solve 0 0 [] []).answers = [] ∧
      (solve 0 0 [] []).forestStats = ForestStats.zero ∧
      (solve 0 0 [] []).overheadStats.treeNodesBuilt = 0 ∧
      (solve 3 0 [⟨0, 1, 0, 5⟩] []).answers = [] ∧
      (solve 3 0 [⟨0, 1, 0, 5⟩] []).overheadStats.verticesInit = 0 ∧
      (solve 0 4 [] []).answers = [] ∧
      (solve 0 4 [] []).overheadStats.treeNodesBuilt = 7 ∧
      (solve 1 1 [⟨0, 0, 0, 1⟩] [⟨0, 0, 0⟩]).answers = [true] ∧
      (solve 1 1 [⟨0, 0, 0, 1⟩] [⟨0, 0, 0⟩]).overheadStats.treeNodesBuilt = 1 := by
  decide

-- Self-loops, empty `[2, 2)`, reversed `[3, 1)`, and lifetimes extending past `T`.
private example :
    let edges : List (TimedEdge 3) :=
      [⟨0, 0, 0, 4⟩, ⟨0, 1, 2, 2⟩, ⟨0, 1, 3, 1⟩, ⟨1, 2, 0, 9⟩]
    let queries : List (ConnectivityQuery 3 4) :=
      [⟨0, 0, 0⟩, ⟨2, 0, 1⟩, ⟨1, 0, 1⟩, ⟨3, 1, 2⟩, ⟨0, 1, 2⟩]
    let res := solve 3 4 edges queries
    res.answers = [true, false, false, true, true] ∧
      res.forestStats.queries = 5 ∧
      res.forestStats.undos ≤ res.forestStats.unions ∧
      res.overheadStats.treeNodesBuilt = 7 ∧
      res.overheadStats.dfsNodesVisited = 7 := by
  decide

end Cslib.Algorithms.Lean.DynamicConnectivity
