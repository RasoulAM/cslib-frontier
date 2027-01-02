/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Stefan Langerman, GPT 5.6
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.CrossoverLayoutData
public import CslibFrontier.Computability.Complexity.Problems.SAT.Geometry
import CslibFrontier.Foundations.Data.List.NodupFlatMap
import CslibFrontier.Foundations.Data.List.TakeQuantifiers

/-!
# Finite certificates for the fixed orthogonal crossover

Finite arithmetic certificates control the full real support of every route. The core has
53 variable vertices, 74 clause vertices and 154 incidences. Four mutually disjoint access routes
connect the signal terminals to the boundary of `[0,240]²`; only the associated terminal may meet
an access route. An external clause uses this access and the terminal's remaining occurrence.

## Main definitions

* `Cslib.Logic.PL.CNF.Crossover.clausePosition`: indexed positions of clause vertices.
* `Cslib.Logic.PL.CNF.Crossover.geometry`: the same drawing as a shared `SAT.LocalGeometry`.

## Main results

* `Cslib.Logic.PL.CNF.Crossover.incidenceRoutes_cover`: exact ordinary CNF literal incidences.
* `Cslib.Logic.PL.CNF.Crossover.routes_contact_check`: finite permitted-contact certificate.
* `Cslib.Logic.PL.CNF.Crossover.geometry_check`: shared `SAT.LocalGeometry.Check` certificate.
* `Cslib.Logic.PL.CNF.Crossover.access_contact_check`: finite access isolation certificate.

## References

* David Lichtenstein, *Planar Formulae and Their Uses*, Figs. 4–5 [Lichtenstein1982].
* MIT–ULB CompGeom Group, *Undecidability of Tiling with a Tromino*, Fig. 8(b) [Tromino2025].

The finite orthogonal certificates are original.
-/

@[expose] public section

namespace Cslib.Logic.PL.CNF.Crossover

open Orthogonal Cslib.Complexity.SAT

/-- The clause position at an index. All indices in `incidenceRoutes` are certified in range. -/
def clausePosition (i : ℕ) : Point := clausePositions.getD i (0, 0)

/-- All variable names, with each local six-copy block listed in order. -/
def splitVariables : List SplitVariable :=
  [.aLeft, .aRight, .bTop, .bBottom, .center] ++
    internalList.flatMap fun v => List.ofFn fun i : Fin 6 => SplitVariable.copy v i

/-- Every variable name is included in the explicit finite vertex list. -/
theorem mem_splitVariables (v : SplitVariable) : v ∈ splitVariables := by
  cases v with
  | aLeft | aRight | bTop | bBottom | center => decide
  | copy v i =>
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨v, mem_internalList v, List.mem_ofFn.mpr ⟨i, rfl⟩⟩

/-- The exact literal-incidence list of the ordinary CNF formula. -/
theorem incidenceRoutes_cover :
    incidenceRoutes.map (fun e => (e.clause, e.var)) =
      splitFormula.zipIdx.flatMap (fun ci => ci.1.map fun l => (ci.2, l.1)) := by
  decide +kernel

/-- The fixed formula and drawing have 74 clauses and 154 incidences. -/
theorem drawing_sizes : clausePositions.length = 74 ∧ incidenceRoutes.length = 154 := by
  decide +kernel

/-- Every literal incidence appears exactly once in the route list. -/
private theorem incidenceEndpoints_nodup :
    (incidenceRoutes.map fun e => (e.clause, e.var)).Nodup := by
  rw [incidenceRoutes_cover]
  simpa only [List.map_map, Function.comp_def] using
    List.nodup_flatMap_zipIdx_map (l := splitFormula) (f := List.map Prod.fst) (by decide +kernel)

private theorem variablePositions_nodup : (splitVariables.map variablePosition).Nodup :=
  by decide +kernel

/-- Variable vertices have distinct positions. -/
theorem variablePosition_injective : Function.Injective variablePosition :=
  fun _ _ => List.inj_on_of_nodup_map variablePositions_nodup
    (mem_splitVariables _) (mem_splitVariables _)

/-- Clause vertices are pairwise distinct. -/
theorem clausePositions_nodup : clausePositions.Nodup := by decide +kernel

/-- No clause vertex is a variable vertex. -/
theorem variablePosition_not_mem_clauses :
    ∀ v, variablePosition v ∉ clausePositions := by decide +kernel

/-- The same drawing indexed by the explicit variable list. Only vertex labels change;
routes, clause order and the 20-unit margin are unchanged. -/
def geometry : LocalGeometry where
  size := 240
  variablePositions := splitVariables.map variablePosition
  clausePositions := clausePositions
  incidenceRoutes := incidenceRoutes.map fun e =>
    ⟨e.clause, splitVariables.idxOf e.var, e.route⟩
  terminalVariables := (List.finRange 4).map fun i => splitVariables.idxOf (splitTerminal i)
  boundaryPorts := (List.finRange 4).map fun i => boundaryPort i
  accessRoutes := (List.finRange 4).map fun i => accessRoute i

private theorem row_checked (e : IncidenceRoute SplitVariable) (he : e ∈ incidenceRoutes) :
    IncidenceRoute.rowCheck 74 20 220 clausePosition variablePosition splitVariables
      incidenceRoutes e = true := by
  suffices checked : incidenceRoutes.all
      (IncidenceRoute.rowCheck 74 20 220 clausePosition variablePosition splitVariables
        incidenceRoutes) = true from List.all_eq_true.mp checked e he
  -- Four rows per kernel reduction bound the peak memory of each certificate.
  iterate 38 (refine List.all_eq_true_of_take_drop 4 (by decide +kernel) ?_)
  decide +kernel

/-- Exhaustive finite contact certificate for the fixed route table. -/
theorem routes_contact_check : ∀ e ∈ incidenceRoutes, ∀ f ∈ incidenceRoutes,
    e ≠ f →
      routeContactCheck (e.commonEndpoints clausePosition variablePosition f)
        e.route f.route = true :=
  (IncidenceRoute.checks_of_rowCheck mem_splitVariables row_checked).2.1

private theorem local_checked (e : IncidenceRoute SplitVariable) (he : e ∈ incidenceRoutes) :
    IncidenceRoute.LocalSpec 74 20 220 clausePosition variablePosition e :=
  (IncidenceRoute.checks_of_rowCheck mem_splitVariables row_checked).1 e he

/-- Every route starts at its clause and ends at its variable, with a valid clause index. -/
theorem incidence_endpoints : ∀ e ∈ incidenceRoutes,
    e.clause < 74 ∧ e.route.head? = some (clausePosition e.clause) ∧
      e.route.getLast? = some (variablePosition e.var) :=
  fun e he => (local_checked e he).1

/-- All incidence routes have proper axis-aligned segments. -/
theorem incidence_orthogonal :
    ∀ e ∈ incidenceRoutes, IsOrthogonal e.route :=
  fun e he => (local_checked e he).2.1

/-- All listed core points are inside the smaller rectangle `[20,220]²`. -/
theorem core_bounds : ∀ e ∈ incidenceRoutes, ∀ p ∈ e.route,
    20 ≤ p.1 ∧ p.1 ≤ 220 ∧ 20 ≤ p.2 ∧ p.2 ≤ 220 :=
  fun e he => (local_checked e he).2.2.1

/-- Exactly 410 proper segments and 2116 units of total Manhattan wire length. -/
theorem route_sizes :
    (incidenceRoutes.map fun e => e.route.consecutivePairs.length).sum = 410 ∧
      (incidenceRoutes.map fun e => wireLength e.route).sum = 2116 := by decide +kernel

/-- Every incidence route lists each bend only once. -/
theorem incidence_points_nodup : ∀ e ∈ incidenceRoutes, e.route.Nodup :=
  fun e he => (local_checked e he).2.2.2.1

/-- Finite simplicity certificate: distinct segments are disjoint except at a shared next bend. -/
theorem incidence_simple_check : ∀ e ∈ incidenceRoutes,
    ∀ a ∈ e.route.consecutivePairs, ∀ b ∈ e.route.consecutivePairs, a ≠ b →
      segmentContactCheck (consecutiveContact a b) a.1 a.2 b.1 b.2 = true :=
  fun e he => (local_checked e he).2.2.2.2

/-- No route visits a nonincident variable vertex. -/
theorem variable_avoidance_check : ∀ e ∈ incidenceRoutes, ∀ v,
    v ≠ e.var → routeContactCheck [] e.route [variablePosition v] = true :=
  (IncidenceRoute.checks_of_rowCheck mem_splitVariables row_checked).2.2.1

/-- No route visits a nonincident clause vertex. -/
theorem clause_avoidance_check : ∀ e ∈ incidenceRoutes, ∀ i : Fin 74,
    i.val ≠ e.clause → routeContactCheck [] e.route [clausePosition i] = true :=
  (IncidenceRoute.checks_of_rowCheck mem_splitVariables row_checked).2.2.2

/-- Complete local certificate, assembled from the checks on the original route labels. -/
theorem geometry_check : LocalGeometry.Check geometry :=
  LocalGeometry.check_of_labelled (labels := splitVariables)
    (clause := IncidenceRoute.clause) (label := IncidenceRoute.var) (route := IncidenceRoute.route)
    rfl rfl mem_splitVariables
    variablePositions_nodup clausePositions_nodup variablePosition_not_mem_clauses
    (by decide +kernel) incidenceEndpoints_nodup local_checked routes_contact_check
    variable_avoidance_check clause_avoidance_check (by decide +kernel)

/-- Four orthogonal access routes, each with its prescribed endpoints. -/
theorem access_endpoints : ∀ i, IsOrthogonal (accessRoute i) ∧
    (accessRoute i).head? = some (boundaryPort i) ∧
      (accessRoute i).getLast? = some (variablePosition (splitTerminal i)) := by decide +kernel

/-- The four access routes are mutually disjoint. -/
theorem access_disjoint_check : ∀ i j, i ≠ j →
    routeContactCheck [] (accessRoute i) (accessRoute j) = true := by decide +kernel

/-- Access to a terminal can meet an incidence route only at that terminal. -/
theorem access_contact_check : ∀ i, ∀ e ∈ incidenceRoutes,
    routeContactCheck (if e.var = splitTerminal i then [variablePosition (splitTerminal i)] else [])
      (accessRoute i) e.route = true := by decide +kernel

end Cslib.Logic.PL.CNF.Crossover
