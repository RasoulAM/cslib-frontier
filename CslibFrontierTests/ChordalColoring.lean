/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: local-only (tests of greedy and chordal graph coloring)

-- Executable checks reduce LexBFS and its private fuel worker.
import all CslibFrontier.Algorithms.Lean.LexBFS.Basic
import CslibFrontier.Algorithms.Lean.ChordalColoring.PolyTime
meta import CslibFrontier.Algorithms.Lean.ChordalColoring.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! Executable coloring examples, a nonoptimal greedy order, duplicate-input checks, the
empty-input and induced-subgraph boundaries, and regression tests for the compiled `@[csimp]`
LexBFS recognition and coloring implementations. -/

set_option linter.privateModule false

namespace CslibFrontierTests.ChordalColoring

open SimpleGraph Cslib.Algorithms.Lean Cslib.ForMathlib.SimpleGraph
open Cslib.Algorithms.Lean.ChordalColoring

/-- Boolean adjacency of a graph with decidable adjacency. -/
abbrev adjOf {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Bool :=
  decide (G.Adj u v)

/-- The fan on a four-vertex path, with vertex zero as its hub. -/
def fan : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v => u = 0 ∨ u.val + 1 = v.val

instance : DecidableRel fan.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The fan uses three colors; the hub is colored first. -/
example : [0, 1, 2, 3, 4].map (chordalColoring (adjOf fan) [0, 1, 2, 3, 4]) =
    [0, 1, 2, 1, 2] := by decide

/-- Partial input colors only the induced path. The omitted hub retains the default zero. -/
example : [0, 1, 2, 3].map (chordalColoring (adjOf fan) [1, 2, 3]) = [0, 0, 1, 0] := by
  decide

/-- Reversing the input order changes the deterministic coloring. -/
example : [0, 1, 2, 3, 4].map (chordalColoring (adjOf fan) [4, 3, 2, 1, 0]) =
    [2, 1, 0, 1, 0] := by decide

/-- Duplicate vertices do not break optimality or introduce extra colors. -/
example : [0, 1, 2, 3, 4].map (chordalColoring (adjOf fan) [0, 1, 2, 1, 3, 4, 0]) =
    [0, 1, 2, 1, 2] := by decide

/-- An edgeless graph needs only color zero. -/
example : (List.finRange 4).map (chordalColoring (adjOf (⊥ : SimpleGraph (Fin 4)))
    (List.finRange 4)) = [0, 0, 0, 0] := by decide

/-- On a clique, every vertex receives a different color. -/
example : (List.finRange 4).map (chordalColoring (adjOf (⊤ : SimpleGraph (Fin 4)))
    (List.finRange 4)) = [0, 1, 2, 3] := by decide

/-- Empty input assigns no nondefault colors, even on a nonempty ambient graph. -/
example : (List.finRange 3).map (chordalColoring (adjOf (⊤ : SimpleGraph (Fin 3))) []) =
    [0, 0, 0] := by decide

/-- A bad elimination order (reverse of visiting order `[0, 3, 1, 2]`) on a four-vertex path
uses three colors. -/
example : (List.finRange 4).map (GreedyColoring.greedy (adjOf (pathGraph 4)) [2, 1, 3, 0]) =
    [0, 1, 2, 0] := by decide

/-- That order is not a PEO, so it does not satisfy the optimality theorem's premise. -/
example : ¬IsPerfectEliminationOrder (pathGraph 4) [2, 1, 3, 0] := by
  rw [isPerfectEliminationOrder_iff_fin]
  decide

/-- LexBFS supplies an order using just two colors on the same path. -/
example : (List.finRange 4).map (chordalColoring (adjOf (pathGraph 4)) (List.finRange 4)) =
    [0, 1, 0, 1] := by decide

private theorem fan_chordal : IsChordal fan :=
  (isPerfectEliminationOrder_iff_fin.mpr (by decide) :
    IsPerfectEliminationOrder fan [4, 3, 2, 1, 0]).isChordal fun v => by
      fin_cases v <;> simp

/-- Every competing coloring of the fan uses at least three colors (even with duplicate inputs). -/
example {k : ℕ}
    (c : (fan.induce {v | v ∈ ([0, 1, 2, 1, 3, 4, 0] : List (Fin 5))}).Coloring (Fin k)) :
    3 ≤ k := by
  have h := lt_of_coloring (fun _ _ _ _ => decide_eq_true_iff)
    (fan_chordal.induce _) c (v := 2) (by simp)
  change 2 < k at h
  omega

/-- A table that omits all edges outside the input path still certifies optimality. -/
example {k : ℕ} (c : (fan.induce {v | v ∈ ([1, 2, 3] : List (Fin 5))}).Coloring (Fin k)) :
    2 ≤ k := by
  let adj (u v : Fin 5) : Bool := match u.val, v.val with
    | 1, 2 | 2, 1 | 2, 3 | 3, 2 => true
    | _, _ => false
  have hadj : ∀ u ∈ [1, 2, 3], ∀ v ∈ [1, 2, 3], adj u v = true ↔ fan.Adj u v := by
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
  have h := lt_of_coloring hadj (fan_chordal.induce _) c (v := 2) (by simp)
  change 1 < k at h
  omega

/-- Smaller colors are genuinely occupied, even when the exclusion set has a gap. -/
example : Cslib.ForMathlib.Finset.firstMissing 4 {0, 1, 3, 4} = 2 := by decide

/-! ### Compiled `@[csimp]` implementation parity and scaling checks -/

private def fan6Graph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3, 4, 5],
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5)]⟩

private def pentagonGraph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]⟩

private def dupLoopGraph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 0], [(0, 0), (1, 0)]⟩

private def undeclaredGraph : Cslib.Complexity.Graph :=
  ⟨[0, 1], [(0, 8), (8, 1)]⟩

private def largeIdGraph : Cslib.Complexity.Graph :=
  ⟨[0, 2 ^ 80], [(0, 2 ^ 80)]⟩

private def cliqueGraph (n : ℕ) : Cslib.Complexity.Graph :=
  let vs := List.range n
  let es := vs.flatMap fun i =>
    (List.range n).filterMap fun j => if i < j then some (i, j) else none
  ⟨vs, es⟩

private def pathGraphObj (n : ℕ) : Cslib.Complexity.Graph :=
  ⟨List.range n, (List.range (n - 1)).map fun i => (i, i + 1)⟩

private def cycleGraphObj (n : ℕ) : Cslib.Complexity.Graph :=
  ⟨List.range n, (n - 1, 0) :: (List.range (n - 1)).map fun i => (i, i + 1)⟩

example : lexBFSGraphImpl fan6Graph = [0, 1, 2, 3, 4, 5] ∧
    lexBFSGraphImpl pentagonGraph = [0, 1, 4, 2, 3] ∧
    lexBFSGraphImpl ⟨[], []⟩ = [] ∧
    lexBFSGraphImpl dupLoopGraph = [0, 1] ∧
    lexBFSGraphImpl undeclaredGraph = [0, 1] ∧
    lexBFSGraphImpl largeIdGraph = [0, 2 ^ 80] := by
  rw [← lexBFSGraph_eq_lexBFSGraphImpl]
  simp only [lexBFSGraph_eq]
  decide

example : chordalColorsGraphImpl fan6Graph = [(5, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 0)] ∧
    chordalColorsGraphImpl ⟨[], []⟩ = [] ∧
    chordalColorsGraphImpl dupLoopGraph = [(1, 1), (0, 0)] ∧
    chordalColorsGraphImpl undeclaredGraph = [(1, 0), (0, 0)] ∧
    chordalColorsGraphImpl largeIdGraph = [(2 ^ 80, 1), (0, 0)] := by
  rw [← chordalColorsGraph_eq_chordalColorsGraphImpl]
  simp only [chordalColorsGraph_eq]
  decide

example : isChordalDecideImpl ⟨[], []⟩ = true ∧
    chordalKColoringDecideImpl ⟨⟨[], []⟩, 0⟩ = true := by
  rw [← isChordalDecide_eq_isChordalDecideImpl,
    ← chordalKColoringDecide_eq_chordalKColoringDecideImpl]
  refine ⟨(mem_chordalGraphs_iff _).mp (fun x => nomatch x.property),
    (mem_chordalKColoring_iff _).mp ⟨(fun x => nomatch x.property),
      ⟨SimpleGraph.Coloring.mk (fun v => nomatch v.property) (fun {v} => nomatch v.property)⟩⟩⟩

/-- info: ([0, 1, 2, 3, 4, 5], [(5, 1), (4, 2), (3, 1), (2, 2), (1, 1), (0, 0)]) -/
#guard_msgs in
#eval (lexBFSGraph fan6Graph, chordalColorsGraph fan6Graph)

/-- info: (true, true, false, false, false) -/
#guard_msgs in
#eval
  (isChordalDecide fan6Graph, chordalKColoringDecide ⟨fan6Graph, 3⟩,
    chordalKColoringDecide ⟨fan6Graph, 2⟩, isChordalDecide pentagonGraph,
    chordalKColoringDecide ⟨pentagonGraph, 5⟩)

/-- info: ([], [], true, true, false, true, true, false, true, true, true) -/
#guard_msgs in
#eval
  (lexBFSGraph ⟨[], []⟩, chordalColorsGraph ⟨[], []⟩, isChordalDecide ⟨[], []⟩,
    chordalKColoringDecide ⟨⟨[], []⟩, 0⟩, chordalKColoringDecide ⟨⟨[7], []⟩, 0⟩,
    chordalKColoringDecide ⟨⟨[7], []⟩, 1⟩, chordalKColoringDecide ⟨dupLoopGraph, 2⟩,
    chordalKColoringDecide ⟨dupLoopGraph, 1⟩, chordalKColoringDecide ⟨undeclaredGraph, 1⟩,
    chordalKColoringDecide ⟨fan6Graph, 2 ^ 80⟩, chordalKColoringDecide ⟨largeIdGraph, 2⟩)

/-- info: (70, 70, true, true, false, true, true, false, false, false) -/
#guard_msgs in
#eval
  let k70 := cliqueGraph 70
  let p500 := pathGraphObj 500
  let c500 := cycleGraphObj 500
  ((lexBFSGraph k70).length, (chordalColorsGraph k70).length, isChordalDecide k70,
    chordalKColoringDecide ⟨k70, 70⟩, chordalKColoringDecide ⟨k70, 69⟩,
    isChordalDecide p500, chordalKColoringDecide ⟨p500, 2⟩, chordalKColoringDecide ⟨p500, 1⟩,
    isChordalDecide c500, chordalKColoringDecide ⟨c500, 500⟩)

end CslibFrontierTests.ChordalColoring
