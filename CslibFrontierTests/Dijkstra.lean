/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Algorithms.Lean.Dijkstra.Native.Binary
import Mathlib.Tactic.FinCases

/-! Runs of Dijkstra's algorithm as a client of the priority-queue, distance-map and graph
interfaces, over the word-RAM memory oracle, and through the bounded-source and native binary
endpoints, including concrete distances, duplicate-seed `boundedDijkstra` admissibility and
pointwise-minimum optimality, exact operation/memory costs, boundary cases (edgeless, sparse,
singleton, unreachable, empty queue, zero-degree scan, invalid-edge fallback, oversized word
bound), and nonvacuity of correctness and cost theorems. -/

set_option linter.privateModule false

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.Algorithms.Dijkstra (ListInstance)
open Cslib.Algorithms.Lean.Dijkstra

namespace DijkstraTests

/-! ### High-level specification client -/

/-- Three vertices, a parallel edge and a shorter path through a third vertex: edges `0 → 1` of
weights `4` and `5`, `0 → 2` of weight `1`, and `2 → 1` of weight `2`, from source `0`. The
distances are `0`, `3` and `1`. -/
def graph : ListInstance where
  n := 3
  adj := ![[(1, 4), (2, 1), (1, 5)], [], [(1, 2)]]
  source := 0

/-- `graph` has `4` edges and largest weight `5`, so keys up to `15` and values below `16`
suffice. -/
example : graph.m = 4 ∧ graph.maxWeight = 5 := by decide

/-- Running the client against the specifications ends with an empty queue and the distances
`0`, `3` and `1` in the distance map. -/
example : let (q, dist, _) := (spec 3 15 16).clientState (init graph) (dijkstra graph.source)
    q = IndexedMinPQ.empty 3 ∧ dist = ![some 0, some 3, some 1] := by
  decide +kernel

/-- The operations, by kind. The parallel edge of weight `5` is read but relaxes nothing, the edge
`2 → 1` decreases the key of `1` from `4` to `3`, and the third extraction visits `1`, which has
no edges. The graph queries meet their bound `min (n + m) (2 m + 1) = 7`. -/
example : ((spec 3 15 16).clientHistory (init graph) (dijkstra graph.source)).map kind =
    [.distance, .insert,
      .extractMin, .graph, .graph, .distance, .distance, .insert,
        .graph, .distance, .distance, .insert, .graph, .distance,
      .extractMin, .graph, .graph, .distance, .distance, .decreaseKey,
      .extractMin, .graph] ∧
    ((spec 3 15 16).clientHistory (init graph) (dijkstra graph.source)).countP
      (kind · = .graph) = maxCount 3 4 .graph := by
  decide +kernel

/-- The correctness theorem applies to `graph`, and gives the distance `3` to vertex `1`. -/
example : (spec 3 15 16).ValidHistory (init graph)
      ((spec 3 15 16).clientHistory (init graph) (dijkstra graph.source)) ∧
    HasDistances graph ((spec 3 15 16).clientState (init graph) (dijkstra graph.source)) :=
  dijkstra_correct graph (by decide) (by decide)

/-- Two vertices and no edge, from source `0`: vertex `1` stays unreached. -/
def edgeless : ListInstance where
  n := 2
  adj := ![[], []]
  source := 0

/-- On `edgeless`, the second round finds the queue empty, and vertex `1` has no distance. -/
example : let (q, dist, _) := (spec 2 0 1).clientState (init edgeless) (dijkstra edgeless.source)
    q = IndexedMinPQ.empty 2 ∧ dist = ![some 0, none] := by
  decide +kernel

/-- Four vertices and one edge `0 → 1`: the counts follow the edges, not the vertices. Two
insertions and three extractions, the last finding the queue empty, meet the bounds
`min n (m + 1) = 2` and `min n (m + 2) = 3`. -/
def sparse : ListInstance where
  n := 4
  adj := ![[(1, 7)], [], [], []]
  source := 0

example : let hist := (spec 4 28 29).clientHistory (init sparse) (dijkstra sparse.source)
    hist.countP (kind · = .insert) = maxCount 4 1 .insert ∧
      hist.countP (kind · = .extractMin) = maxCount 4 1 .extractMin := by
  decide +kernel

/-- Under binary-heap-style charges of `2` per queue operation, the cost theorem bounds the cost
on `graph` by `3 · 2 + 3 · 2 + 4 · 2 + 3 + 3 · 4 + 1 = 36`, the lesser of the two forms of the
budget. -/
example : (spec 3 15 16).CostHoare (charge fun _ _ => 2) (· = init graph) (dijkstra graph.source)
    (fun _ => HasDistances graph) (fun _ => 36) :=
  (costHoare_dijkstra (K := 15) (V := 16) (cI := 2) (cE := 2) (cD := 2) graph (by decide)
    (by decide) _ (fun _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl)).consequence
    (fun _ h => h) (fun _ _ h => h) fun _ _ => by decide

/-- The asymptotic binary-heap-style bound applies to `graph` with charges of `2` per queue
operation, which is `⌊log₂ 3⌋ + 1`. -/
example : ∃ b, (spec 3 15 16).CostHoare (charge fun _ _ => 2) (· = init graph)
    (dijkstra graph.source) (fun _ => HasDistances graph) (fun _ => b) := by
  obtain ⟨f, _, _, hf⟩ := exists_costHoare_logLinear 1
  exact ⟨_, hf graph 15 16 (by decide) (by decide) _ fun _ _ => by
    rw [show Nat.log 2 graph.n = 1 from Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)]⟩

/-! ### Bounded multi-source client and duplicate-seed regressions -/

section BoundedDuplicateSeeds

/-- Two-vertex bounded graph: each vertex starts with its self-loop bound `(u, 10)`, and vertex `0`
has an outgoing edge `(1, 1)` to vertex `1`. -/
def boundedAdj : AdjacencyList.State 2
  | 0 => [(0, 10), (1, 1)]
  | 1 => [(1, 10)]

/-- Initial state `(empty, empty, boundedAdj)` for `boundedDijkstra` at `K = 20, V = 21`. -/
def boundedInit : (spec 2 20 21).State :=
  (IndexedMinPQ.empty 2, Dictionary.empty 2, boundedAdj)

theorem boundedAdj_spec {l : List (Fin 2 × ℕ)} (hlK : ∀ e ∈ l, e.2 ≤ 20) :
    ∃ dist : Dictionary.State 2,
      (spec 2 20 21).ValidHistory boundedInit
        ((spec 2 20 21).clientHistory boundedInit (boundedDijkstra l)) ∧
      (spec 2 20 21).clientState boundedInit (boundedDijkstra l) =
        (IndexedMinPQ.empty 2, dist, boundedAdj) ∧
      (∀ v d, (v, d) ∈ l → ∃ d' ≤ d, dist v = some d') ∧
      (∀ v d, dist v = some d → Passes boundedAdj (fun _ => 10) l v d) := by
  have hβ : ∀ u : Fin 2, (boundedAdj u).head? = some (u, 10) := fun u => by fin_cases u <;> rfl
  have hK : ∀ (u v : Fin 2) (c : ℕ), (v, c) ∈ boundedAdj u → 10 + c ≤ 20 + 1 := fun u v c hc => by
    fin_cases u <;> fin_cases v <;> simp only [boundedAdj, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hc <;> omega
  obtain ⟨dist, hv, hst, hstart, hpass, -, -⟩ :=
    boundedDijkstra_spec (V := 21) (l := l) hβ hlK hK (by decide) (fun _ => 1)
  exact ⟨dist, hv, hst, hstart, hpass⟩

/-- Duplicate seeds `[(0, 0), (0, 5)]` (shorter distance first, worse duplicate second):
`seed` queries `getDist 0`, ignores `(0, 5)` without issuing a second `.insert`, preserves
`ValidHistory`, and keeps `dist 0 = some 0` (`dist 1 = some 1`). -/
example :
    (spec 2 20 21).ValidHistory boundedInit
      ((spec 2 20 21).clientHistory boundedInit (boundedDijkstra [(0, 0), (0, 5)])) ∧
      (let (q, dist, _) := (spec 2 20 21).clientState boundedInit (boundedDijkstra [(0, 0), (0, 5)])
      q = IndexedMinPQ.empty 2 ∧ dist = ![some 0, some 1]) :=
  ⟨(boundedAdj_spec (by decide)).choose_spec.1, by decide +kernel⟩

/-- Duplicate seeds `[(0, 5), (0, 0)]` (worse distance first, shorter duplicate second):
`seed` queries `getDist 0`, lowers `0` to `0` via `.decreaseKey 0 0`, preserves `ValidHistory`,
and finishes with `dist 0 = some 0` (`dist 1 = some 1`). -/
example :
    (spec 2 20 21).ValidHistory boundedInit
      ((spec 2 20 21).clientHistory boundedInit (boundedDijkstra [(0, 5), (0, 0)])) ∧
      (((spec 2 20 21).clientHistory boundedInit (seed [(0, 5), (0, 0)])).map kind =
        [.distance, .distance, .insert, .distance, .distance, .decreaseKey] ∧
      let (q, dist, _) := (spec 2 20 21).clientState boundedInit (boundedDijkstra [(0, 5), (0, 0)])
      q = IndexedMinPQ.empty 2 ∧ dist = ![some 0, some 1]) :=
  ⟨(boundedAdj_spec (by decide)).choose_spec.1, by decide +kernel⟩

/-- Equal duplicate seeds `[(0, 3), (0, 3)]`: the second `(0, 3)` is a no-op after `getDist 0`,
`ValidHistory` holds, and `dist 0 = some 3` (`dist 1 = some 4`). -/
example :
    (spec 2 20 21).ValidHistory boundedInit
      ((spec 2 20 21).clientHistory boundedInit (boundedDijkstra [(0, 3), (0, 3)])) ∧
      (((spec 2 20 21).clientHistory boundedInit (seed [(0, 3), (0, 3)])).map kind =
        [.distance, .distance, .insert, .distance] ∧
      let (q, dist, _) := (spec 2 20 21).clientState boundedInit (boundedDijkstra [(0, 3), (0, 3)])
      q = IndexedMinPQ.empty 2 ∧ dist = ![some 3, some 4]) :=
  ⟨(boundedAdj_spec (by decide)).choose_spec.1, by decide +kernel⟩

/-- Multi-vertex duplicate seed list of length `4 > 2` (so `(l.map Prod.fst).Nodup` is `False`):
`boundedDijkstra_spec` applies without any `Nodup` hypothesis and certifies `ValidHistory`,
pointwise-minimum seed optimality, and `Passes`. -/
example :
    let l : List (Fin 2 × ℕ) := [(0, 4), (1, 9), (0, 0), (0, 5)]
    ¬(l.map Prod.fst).Nodup ∧
    ∃ dist : Dictionary.State 2,
      (spec 2 20 21).ValidHistory boundedInit
        ((spec 2 20 21).clientHistory boundedInit (boundedDijkstra l)) ∧
      (spec 2 20 21).clientState boundedInit (boundedDijkstra l) =
        (IndexedMinPQ.empty 2, dist, boundedAdj) ∧
      (∀ v d, (v, d) ∈ l → ∃ d' ≤ d, dist v = some d') ∧
      (∀ v d, dist v = some d → Passes boundedAdj (fun _ => 10) l v d) :=
  ⟨by decide, boundedAdj_spec (by decide)⟩

end BoundedDuplicateSeeds

/-! ### Memory-oracle client -/

section MemoryClient

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.Dijkstra (encodeDist)

/-- The input words: `n`, the source, four offsets and four edges. -/
example : graph.encode = [3, 0, 0, 3, 3, 4, 1, 4, 2, 1, 1, 5, 1, 2] := by decide

/-- The memory of the input convention. -/
def memInput : Cslib.DataStructure.Memory.State :=
  Cslib.DataStructure.Memory.State.init graph.encode

/-- The cells just past the input hold the encoded distances `0 + 1`, `3 + 1` and `1 + 1`,
every memory operation is admissible at word size `16`, and the exact memory cost is `75` within
`memCost 3 4 = 520`. -/
example :
    (List.finRange 3).map (fun v =>
      ((Cslib.DataStructure.Memory.spec 16).clientState memInput Memory.run).mem
        (graph.outAddr v)) = [1, 4, 2] ∧
    (Cslib.DataStructure.Memory.spec 16).ValidHistory memInput
      ((Cslib.DataStructure.Memory.spec 16).clientHistory memInput Memory.run) ∧
    (Cslib.DataStructure.Memory.spec 16).totalCost Cslib.DataStructure.Memory.charge memInput
      ((Cslib.DataStructure.Memory.spec 16).clientHistory memInput Memory.run) = 75 ∧
    Memory.memCost 3 4 = 520 := by
  decide +kernel

/-- The word size `16` holds `8 (n + m + 2) (W + 2) = 504`, so `run_spec` applies. -/
theorem memFits : Fits 16 (8 * (graph.n + graph.m + 2) * (graph.maxWeight + 2)) := by decide

/-- By `run_spec`, the cell of vertex `1` holds its encoded distance. -/
example : ((Cslib.DataStructure.Memory.spec 16).clientState memInput Memory.run).mem
    (graph.outAddr ⟨1, by decide⟩) = encodeDist (graph.dist graph.source ⟨1, by decide⟩) :=
  (Memory.run_spec graph memFits).2.1 _

/-- A word size too small for the input: `504` does not fit eight bits. -/
example : ¬Fits 8 (8 * (graph.n + graph.m + 2) * (graph.maxWeight + 2)) := by decide

end MemoryClient

/-! ### Bounded-source transport regressions -/

section NativeSource

/-- Concrete source methods with an empty one-vertex heap. -/
def sourceMethods : Methods (spec 1 0 0) (Cslib.DataStructure.Memory.spec 4) :=
  Memory.memMethods 1 0 0 4 ⟨⟨5, 1⟩, 6⟩ ⟨4, 1⟩ (Memory.inputGraph 1 0)

/-- An empty extraction exits without executing the remaining thirty-six rounds. -/
example : (Cslib.DataStructure.Memory.spec 4).runClient ⟨fun _ => 0, 10⟩
    (Native.loopView sourceMethods 37) =
    ((), ⟨fun _ => 0, 10⟩, [Cslib.DataStructure.Memory.Op.read 5]) := by
  rw [Native.loopView_eq]
  rfl

/-- Even a zero-degree scan retains both offset queries and leaves all memory unchanged. -/
example : (Cslib.DataStructure.Memory.spec 4).runClient ⟨fun _ => 0, 10⟩
    (Native.scanView sourceMethods 0 0) =
    ((), ⟨fun _ => 0, 10⟩,
      [Cslib.DataStructure.Memory.Op.read 3, Cslib.DataStructure.Memory.Op.read 4]) := by
  rw [Native.scanView_eq]
  rfl

/-- An invalid edge target with a nonzero weight, as a source-behavior test. -/
def malformedMemory (a : ℕ) : ℕ := if a = 5 then 9 else if a = 6 then 15 else 0

/-- The invalid-target fallback uses the current vertex and zero weight, retaining all queried
cells, both writes and the unchanged frontier. -/
example :
    (Cslib.DataStructure.Memory.spec 5).runClient ⟨malformedMemory, 30⟩
      (Native.relaxWord (fun v k => Cslib.DataStructure.Memory.write (20 + v) k)
        (fun v k => Cslib.DataStructure.Memory.write (21 + v) k) ⟨10, 1⟩
        ⟨⟨3, 2⟩, ⟨5, 2⟩⟩ 1 0 7 0) =
      ((), ⟨Function.update (Function.update malformedMemory 10 8) 20 7, 30⟩,
        [Cslib.DataStructure.Memory.Op.read 3, .read 5, .read 6, .read 10, .write 10 8,
          .write 20 7]) := by
  rfl

/-- `boundedSearchWord` reads the tentative-distance cell before inserting the source vertex. -/
example :
    (Cslib.DataStructure.Memory.spec 5).runClient ⟨fun _ => 0, 30⟩
      (Native.boundedSearchWord (pure none)
        (fun v k => Cslib.DataStructure.Memory.write (20 + v) k)
        (fun v k => Cslib.DataStructure.Memory.write (21 + v) k) ⟨10, 1⟩
        ⟨⟨3, 2⟩, ⟨5, 2⟩⟩ 1 0) =
      ((), ⟨Function.update (Function.update (fun _ => 0) 10 1) 20 0, 30⟩,
        [Cslib.DataStructure.Memory.Op.read 10, .write 10 1, .write 20 0]) := by
  rfl

end NativeSource

/-! ### Native binary endpoint -/

section NativeBinary

open Cslib.WordRAM Cslib.WordRAM.Realization

/-- One vertex without an outgoing edge. -/
def singleton : ListInstance := ⟨1, fun _ => [], 0⟩

/-- One weighted edge and one unreachable vertex. -/
def oneEdge : ListInstance := ⟨3, fun u => if u = 0 then [(1, 7)] else [], 0⟩

/-- The exact source memory and frontier for the singleton instance. -/
theorem singleton_result :
    ((Cslib.DataStructure.Memory.spec 6).clientState
        (Cslib.DataStructure.Memory.State.init singleton.encode) Memory.run).mem
        (singleton.outAddr singleton.source) = 1 ∧
      ((Cslib.DataStructure.Memory.spec 6).clientState
        (Cslib.DataStructure.Memory.State.init singleton.encode) Memory.run).frontier = 11 :=
  by decide +kernel

/-- The source performs the relaxation but leaves the unreachable distance absent. -/
theorem oneEdge_result :
    ((Cslib.DataStructure.Memory.spec 9).clientState
        (Cslib.DataStructure.Memory.State.init oneEdge.encode) Memory.run).mem
        (oneEdge.outAddr oneEdge.source) = 1 ∧
      ((Cslib.DataStructure.Memory.spec 9).clientState
        (Cslib.DataStructure.Memory.State.init oneEdge.encode) Memory.run).mem
        (oneEdge.outAddr ⟨1, by decide⟩) = 8 ∧
      ((Cslib.DataStructure.Memory.spec 9).clientState
        (Cslib.DataStructure.Memory.State.init oneEdge.encode) Memory.run).mem
        (oneEdge.outAddr ⟨2, by decide⟩) = 0 ∧
      ((Cslib.DataStructure.Memory.spec 9).clientState
        (Cslib.DataStructure.Memory.State.init oneEdge.encode) Memory.run).frontier = 23 :=
  by decide +kernel

/-- One fixed native program handles both runtime raw memories with actual charged flat runs
and exact source-state preservation. -/
example :
    ∃ r pc : ℕ, ∃ prog : Program .exact r, ∃ frontier : Fin r,
      (∃ (y : Data r) (steps : ℕ), Runs 6 prog (State.init singleton.encode) ⟨pc, y⟩ steps ∧
        step 6 prog ⟨pc, y⟩ = .halt 0 ∧ y.mem (singleton.outAddr singleton.source) = 1 ∧
        y.regs frontier = 11) ∧
      (∃ (y : Data r) (steps : ℕ), Runs 9 prog (State.init oneEdge.encode) ⟨pc, y⟩ steps ∧
        step 9 prog ⟨pc, y⟩ = .halt 0 ∧ y.mem (oneEdge.outAddr oneEdge.source) = 1 ∧
        y.mem (oneEdge.outAddr ⟨1, by decide⟩) = 8 ∧ y.mem (oneEdge.outAddr ⟨2, by decide⟩) = 0 ∧
        y.regs frontier = 23) := by
  obtain ⟨r, _, pc, prog, frontier, he⟩ := Native.Binary.exists_program_state
  refine ⟨r, pc, prog, frontier, ?_, ?_⟩
  · obtain ⟨y, steps, hrun, hhalt, hm, _, _⟩ := he singleton 6 (by decide)
    refine ⟨y, steps, hrun, hhalt, ?_, ?_⟩
    · exact (congrArg (fun s : Cslib.DataStructure.Memory.State =>
        s.mem (singleton.outAddr singleton.source)) hm).trans singleton_result.1
    · exact (congrArg Cslib.DataStructure.Memory.State.frontier hm).trans singleton_result.2
  · obtain ⟨y, steps, hrun, hhalt, hm, _, _⟩ := he oneEdge 9 (by decide)
    refine ⟨y, steps, hrun, hhalt, ?_, ?_, ?_, ?_⟩
    · exact (congrArg (fun s : Cslib.DataStructure.Memory.State =>
        s.mem (oneEdge.outAddr oneEdge.source)) hm).trans oneEdge_result.1
    · exact (congrArg (fun s : Cslib.DataStructure.Memory.State =>
        s.mem (oneEdge.outAddr ⟨1, by decide⟩)) hm).trans oneEdge_result.2.1
    · exact (congrArg (fun s : Cslib.DataStructure.Memory.State =>
        s.mem (oneEdge.outAddr ⟨2, by decide⟩)) hm).trans oneEdge_result.2.2.1
    · exact (congrArg Cslib.DataStructure.Memory.State.frontier hm).trans oneEdge_result.2.2.2

end NativeBinary

end DijkstraTests
