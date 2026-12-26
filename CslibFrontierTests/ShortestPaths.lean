/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.MinPlus
import CslibFrontier.Algorithms.ShortestPaths.Closure
import Mathlib.Data.ZMod.Defs

/-!
# All-pairs shortest paths and certifying Bellman–Ford potential tests

Kernel-checked runs of:
* Floyd–Warshall, repeated squaring, and the `(min, +)` tripartite reduction over
  `MinTropical (WithTop ℤ)` with a negative edge and exact query counts;
* Certifying Bellman–Ford (`ArcGraph.findNegCycleOrPotential`) on boundary multigraphs: a feasible
  graph with a negative edge, a negative 2-cycle, parallel arcs between the same endpoints, and a
  negative self-loop;
* `close` and its materialized `@[csimp]` replacement `closeImpl` across empty pivot lists,
  negative-cycle stops, duplicate and partial pivot lists (exercising off-pivot replay and
  coincidental pivot row/column matches with distinct direct entries), a non-monotone linearly
  ordered commutative monoid (`ZMod 3`), and compiled `#guard` all-pairs checks on 40-vertex DAG
  and dense matrices.
-/

namespace CslibFrontierTests.ShortestPaths

open MinTropical Cslib.Query Cslib.Algorithms.ShortestPaths

/-- Weights in `ℤ ∪ {∞}`, with `0 = ∞` (no edge) and `1 = 0`. -/
abbrev T := MinTropical (WithTop ℤ)

/-- The honest oracle: an addition query is a minimum, a multiplication query adds weights. -/
def oracle : {ι : Type} → ArithQuery T ι → ι
  | _, .add a b => a + b
  | _, .sub a _ => a
  | _, .mul a b => a * b

theorem oracle_add (a b : T) : oracle (.add a b) = a + b := rfl
theorem oracle_mul (a b : T) : oracle (.mul a b) = a * b := rfl

/-- The finite weight `x`. -/
def w (x : ℤ) : T := trop (x : WithTop ℤ)

instance : DecidableEq (Matrix (Fin 3) (Fin 3) T) :=
  inferInstanceAs (DecidableEq (Fin 3 → Fin 3 → T))

/-- Edges `0 → 1` (weight `4`), `0 → 2` (`5`), `1 → 2` (`-2`) and `2 → 1` (`3`); the only cycle
`1 → 2 → 1` has weight `1`. -/
def W₃ : Matrix (Fin 3) (Fin 3) T := Matrix.of ![![0, w 4, w 5], ![0, 0, w (-2)], ![0, w 3, 0]]

/-- Its shortest distances: `0 → 2` goes through `1` with weight `2`. -/
def D₃ : Matrix (Fin 3) (Fin 3) T :=
  Matrix.of ![![w 0, w 4, w 2], ![0, w 0, w (-2)], ![0, w 3, w 0]]

/-- Changing `2 → 1` to weight `1` makes `1 → 2 → 1` a negative cycle. -/
def Wneg : Matrix (Fin 3) (Fin 3) T := Matrix.of ![![0, w 4, w 5], ![0, 0, w (-2)], ![0, w 1, 0]]

/-! ### Negative-cycle detection -/

example : NoNegCycle W₃ := by decide +kernel
example : ¬ NoNegCycle Wneg := by decide +kernel

/-! ### Runs and query counts -/

example : (floydWarshall 3 W₃).eval oracle = D₃ := by decide +kernel
example : (floydWarshall 3 W₃).countQueries oracle = 54 := by decide +kernel

example : (apspBySquaring (schoolbookMatMul 3 3 3) W₃).eval oracle = D₃ := by decide +kernel
/-- One squaring (`⌈log₂ 2⌉ = 1`) of `27` multiplications and `18` additions. -/
example : (apspBySquaring (schoolbookMatMul 3 3 3) W₃).countQueries oracle = 45 := by decide +kernel

example : (schoolbookMatMul 3 3 3 W₃ W₃).eval oracle = W₃ * W₃ := by decide +kernel
/-- The (min,+) product through Floyd–Warshall on the `9`-vertex tripartite graph. -/
example : (minPlusViaAPSP (floydWarshall (3 * 3)) W₃ Wneg).eval oracle = W₃ * Wneg := by
  decide +kernel

/-! ### The general theorems, instantiated -/

example : IsShortestDistances W₃ D₃ := by
  have h := isShortestDistances_floydWarshall oracle oracle_add oracle_mul
    (show NoNegCycle W₃ by decide +kernel)
  rwa [show (floydWarshall 3 W₃).eval oracle = D₃ by decide +kernel] at h

example : IsShortestDistances W₃ ((1 + W₃) ^ 2) :=
  isShortestDistances_one_add_pow (by decide +kernel) (by simp)

/-! ### Certifying Bellman–Ford on multigraph boundaries (`ArcGraph`) -/

private structure TestArc (V : Type) where
  src : V
  dst : V
  weight : ℤ
  deriving DecidableEq

private def testGraph (V : Type) : ArcGraph V (TestArc V) ℤ where
  src := TestArc.src
  dst := TestArc.dst
  weight := TestArc.weight

/-- Weighted arc list with negative edge `1 → 2` (`-2`) and no negative cycles (`1 → 2 → 1` has
weight `1`). -/
private def potArcs : List (TestArc (Fin 3)) :=
  [⟨0, 1, 4⟩, ⟨0, 2, 5⟩, ⟨1, 2, -2⟩, ⟨2, 1, 3⟩]

/-- Changing `2 → 1` to weight `1` creates the negative 2-cycle `1 → 2 → 1` of weight `-1`. -/
private def negArcs : List (TestArc (Fin 3)) :=
  [⟨0, 1, 4⟩, ⟨0, 2, 5⟩, ⟨1, 2, -2⟩, ⟨2, 1, 1⟩]

/-- Parallel arcs `0 → 1` of weights `5` and `-3` together with `1 → 0` of weight `2` create a
negative 2-cycle of weight `-1` using the lighter parallel arc. -/
private def parallelArcs : List (TestArc (Fin 2)) :=
  [⟨0, 1, 5⟩, ⟨0, 1, -3⟩, ⟨1, 0, 2⟩]

/-- On `potArcs`, certifying Bellman–Ford returns a feasible potential `π`. -/
example :
    ((testGraph (Fin 3)).findNegCycleOrPotential (List.finRange 3) potArcs).elim
      (fun _ => false)
      (fun π => potArcs.all fun e => decide (π e.dst ≤ π e.src + e.weight)) = true := by
  decide +kernel

/-- On `negArcs`, certifying Bellman–Ford extracts a simple negative-weight cycle of weight `-1`. -/
example :
    ((testGraph (Fin 3)).findNegCycleOrPotential (List.finRange 3) negArcs).elim
      (fun cyc => decide ((testGraph (Fin 3)).IsSimpleCycle (· ∈ negArcs) cyc) &&
        decide ((testGraph (Fin 3)).walkWeight cyc = -1))
      (fun _ => false) = true := by
  decide +kernel

/-- On `parallelArcs`, certifying Bellman–Ford extracts the negative cycle through the lighter
parallel arc. -/
example :
    ((testGraph (Fin 2)).findNegCycleOrPotential (List.finRange 2) parallelArcs).elim
      (fun cyc => decide ((testGraph (Fin 2)).IsSimpleCycle (· ∈ parallelArcs) cyc) &&
        decide ((testGraph (Fin 2)).walkWeight cyc = -1))
      (fun _ => false) = true := by
  decide +kernel

/-- On a negative self-loop, certifying Bellman–Ford extracts `[⟨0, 0, -1⟩]`. -/
example :
    (testGraph (Fin 1)).findNegCycleOrPotential (List.finRange 1) [⟨0, 0, -1⟩] =
      Sum.inl [⟨0, 0, -1⟩] := by
  decide +kernel

/-! ### Materialized `closeImpl` correctness and boundary regressions -/

private def closeTestMat (D : Fin 4 → Fin 4 → WithTop ℤ) (ks : List (Fin 4)) :
    Fin 4 ⊕ List (List (WithTop ℤ)) :=
  match closeImpl D ks with
  | .inl k => .inl k
  | .inr D' => .inr ((List.finRange 4).map fun i => (List.finRange 4).map fun j => D' i j)

private def closeSpecMat (D : Fin 4 → Fin 4 → WithTop ℤ) (ks : List (Fin 4)) :
    Fin 4 ⊕ List (List (WithTop ℤ)) :=
  match closeWith (fun M => M) relax D ks with
  | .inl k => .inl k
  | .inr D' => .inr ((List.finRange 4).map fun i => (List.finRange 4).map fun j => D' i j)

/-- A 4-vertex matrix with negative edge `1 -> 2` (`-2`), positive return `2 -> 1` (`3`),
and an off-pivot vertex `3`. -/
private def partialD : Fin 4 → Fin 4 → WithTop ℤ := fun i j =>
  match i.val, j.val with
  | 0, 1 => (4 : ℤ)
  | 0, 2 => (5 : ℤ)
  | 1, 2 => (-2 : ℤ)
  | 2, 1 => (3 : ℤ)
  | 2, 3 => (1 : ℤ)
  | 3, 0 => (2 : ℤ)
  | _, _ => ⊤

/-- Empty pivot list returns the original matrix unchanged. -/
example : closeTestMat partialD [] = closeSpecMat partialD [] := by
  decide +kernel

/-- Partial pivot list with a repeated pivot `[1, 2, 1]` exercises both pivot-table hits and
off-pivot fallback replay for vertices `0` and `3`. -/
example : closeTestMat partialD [1, 2, 1] = closeSpecMat partialD [1, 2, 1] := by
  decide +kernel

/-- Closing through all 4 vertices agrees entrywise between `closeImpl` and `closeWith`. -/
example : closeTestMat partialD (List.finRange 4) = closeSpecMat partialD (List.finRange 4) := by
  decide +kernel

/-- Negative cycle `1 -> 2 -> 1` (weight `-1`) stops at pivot `2` in both `closeImpl` and
`closeWith`. -/
private def negCycleD : Fin 4 → Fin 4 → WithTop ℤ := fun i j =>
  if i = 2 ∧ j = 1 then (1 : ℤ) else partialD i j

example : closeTestMat negCycleD (List.finRange 4) = .inl 2 ∧
    closeSpecMat negCycleD (List.finRange 4) = .inl 2 := by
  decide +kernel

/-- Off-pivot vertex `2` has the exact same row and column against pivots `[0, 1]` as pivot `0`,
but a different direct entry `D 2 2 = 10` vs `D 0 0 = 7`; the direct-entry guard prevents returning
`P_final[0][0]` for `(2, 2)`. -/
private def dupRowColD : Fin 3 → Fin 3 → WithTop ℤ := fun i j =>
  match i.val, j.val with
  | 0, 0 => (7 : ℤ)
  | 0, 1 => (5 : ℤ)
  | 1, 0 => (5 : ℤ)
  | 1, 1 => (0 : ℤ)
  | 2, 0 => (7 : ℤ)
  | 2, 1 => (5 : ℤ)
  | 0, 2 => (7 : ℤ)
  | 1, 2 => (5 : ℤ)
  | 2, 2 => (10 : ℤ)
  | _, _ => ⊤

example :
    (match closeImpl dupRowColD [0, 1] with
     | .inl _ => none
     | .inr D' => some (D' 2 2, D' 0 0)) =
      some (((10 : ℤ) : WithTop ℤ), ((7 : ℤ) : WithTop ℤ)) ∧
    (match closeWith (fun M => M) relax dupRowColD [0, 1] with
     | .inl _ => none
     | .inr D' => some (D' 2 2, D' 0 0)) =
      some (((10 : ℤ) : WithTop ℤ), ((7 : ℤ) : WithTop ℤ)) := by
  decide +kernel

/-- Non-monotone linearly ordered commutative monoid (`ZMod 3` with `0 < 1 < 2`): `close` and
`closeImpl` both return `1` (not `2`), confirming soundness without `IsOrderedAddMonoid`. -/
example :
    letI : LinearOrder (ZMod 3) := inferInstanceAs (LinearOrder (Fin 3))
    (match closeImpl (G := ZMod 3) (fun _ _ : Fin 1 => ((2 : ZMod 3) : WithTop (ZMod 3))) [0] with
     | .inl _ => none
     | .inr D' => some (D' 0 0)) = some ((1 : ZMod 3) : WithTop (ZMod 3)) := by
  decide +kernel

/-- Equational check linking `close` to `closeImpl` via `close_eq_closeImpl`. -/
example : close partialD [1, 2, 1] = closeImpl partialD [1, 2, 1] := by
  rw [close_eq_closeImpl]

private def allPairsChecksum (m : ℕ) (dense : Bool) : ℕ :=
  let D : Fin m → Fin m → WithTop ℤ := fun i j =>
    if i == j then (0 : ℤ)
    else if i.val + 1 == j.val then (1 : ℤ)
    else if i.val < j.val then ((j.val - i.val + 2 : ℕ) : ℤ)
    else if dense then ((i.val - j.val + 5 : ℕ) : ℤ)
    else ⊤
  match close D (List.finRange m) with
  | .inl k => k.val
  | .inr D' =>
    (List.finRange m).foldl (fun acc i =>
      (List.finRange m).foldl (fun acc2 j =>
        match D' i j with
        | ⊤ => acc2
        | (z : ℤ) => acc2 + z.natAbs) acc) 0

-- Compiled runtime checks verifying `closeImpl` on 40-vertex DAG and dense graphs.
set_option linter.hashCommand false in
#guard allPairsChecksum 10 false = 165

set_option linter.hashCommand false in
#guard allPairsChecksum 40 false = 10660

set_option linter.hashCommand false in
#guard allPairsChecksum 40 true = 25220

end CslibFrontierTests.ShortestPaths
