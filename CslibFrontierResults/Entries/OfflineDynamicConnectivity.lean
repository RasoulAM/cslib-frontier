/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.DynamicConnectivity.Offline

/-!
# Collected results: offline dynamic connectivity with rollback union-find
-/

register_result "offline-dynamic-connectivity-rollback-union-find" where
  title := "Offline dynamic connectivity over a time segment tree with rollback union-find"
  topic := "graph algorithms"
  original := true
  sources := []
  theorems := [
    Cslib.Algorithms.Lean.DynamicConnectivity.countP_canonicalIntervals_eq,
    Cslib.Algorithms.Lean.DynamicConnectivity.length_canonicalIntervals_le,
    Cslib.Algorithms.Lean.DynamicConnectivity.solve_answers_length,
    Cslib.Algorithms.Lean.DynamicConnectivity.solve_answers_getElem_eq_true_iff,
    Cslib.Algorithms.Lean.DynamicConnectivity.solve_forestStats_bounds,
    Cslib.Algorithms.Lean.DynamicConnectivity.solve_overheadStats_bounds
  ]
  corollaries := [
    Cslib.DataStructure.DisjointSet.RollbackUnionFind.undoArr_link,
    Cslib.DataStructure.DisjointSet.RollbackUnionFind.findRoot_steps_le_log_add_one,
    Cslib.DataStructure.DisjointSet.RollbackUnionFind.rollbackTo_applyEdges,
    Cslib.DataStructure.DisjointSet.RollbackUnionFind.rollbackTo_applyEdges_undos_le,
    Cslib.Algorithms.Lean.DynamicConnectivity.pathEdges_insertEdges_perm,
    Cslib.Algorithms.Lean.DynamicConnectivity.dfs_spec
  ]
  review := .recorded
  reviewNote := "Library-original formalization of classical offline dynamic connectivity; \
    recorded awaiting independent non-author statement and definition check."
  scope := "Library-original formalization of classical offline dynamic connectivity over a \
    midpoint-split binary time interval tree on [0, T) backed by RollbackUnionFind (union by rank \
    without path compression, stack marks, and exact state restoration; background literature: \
    CLRS2009 Chapter 21, Tarjan1975, DIL2007). For arbitrary finite vertex count n, time horizon \
    T, half-open edge lifetimes [startTime, endTime) (including empty/reversed intervals, \
    self-loops, overlapping duplicate edges, and lifetimes extending past T), and arbitrary \
    queries, solve answers every query in original query order iff the endpoints are \
    SimpleGraph.Reachable in the active graph activeGraph edges q.time.val, using at most \
    E * (2 * Nat.log 2 T + 2) unions, at most unions undos, exact Q queries, and at most \
    2 * (unions + Q) * (Nat.log 2 n + 1) parent-pointer inspections, with initialization \
    and tree-traversal overhead reported separately in OverheadStats. Counters measure abstract \
    operations in pure Lean rather than Word-RAM or multi-tape Turing machine instruction counts \
    and exclude non-linear array-copy overhead."
