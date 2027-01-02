/-
Copyright (c) 2026 lean-trominoes contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Stefan Langerman, GPT 5.6
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PairedCrossoverLayoutData
public import CslibFrontier.Computability.Complexity.Problems.SAT.Geometry
import CslibFrontier.Foundations.Data.List.NodupFlatMap
import CslibFrontier.Foundations.Data.List.TakeQuantifiers

/-!
# Finite certificates for the paired-port orthogonal crossover

Finite arithmetic certificates control the full real support of every route. The core has
57 variable vertices, 78 clause vertices and 162 incidences. Eight mutually disjoint access routes
connect the signal terminals to the boundary of `[0,240]²`; only the associated terminal may meet
an access route. An external clause uses this access and the terminal's remaining occurrence.

## Main definitions

* `Cslib.Logic.PL.CNF.PairedCrossover.clausePosition`: indexed positions of clause vertices.
* `Cslib.Logic.PL.CNF.PairedCrossover.geometry`: the same drawing as a shared `SAT.LocalGeometry`.

## Main results

* `Cslib.Logic.PL.CNF.PairedCrossover.incidenceRoutes_cover`: exact ordinary CNF literal incidences.
* `Cslib.Logic.PL.CNF.PairedCrossover.routes_contact_check`: finite permitted-contact certificate.
* `Cslib.Logic.PL.CNF.PairedCrossover.geometry_check`: shared `SAT.LocalGeometry.Check` certificate.
* `Cslib.Logic.PL.CNF.PairedCrossover.access_contact_check`: finite access isolation certificate.

## References

* David Lichtenstein, *Planar Formulae and Their Uses*, Figs. 4–5 [Lichtenstein1982].
* MIT–ULB CompGeom Group, *Undecidability of Tiling with a Tromino*, Fig. 8(b) [Tromino2025].

The paired modification and its finite orthogonal certificates are original.
-/

@[expose] public section

namespace Cslib.Logic.PL.CNF.PairedCrossover

open Orthogonal Cslib.Complexity.SAT

/-- The clause position at an index. All indices in `incidenceRoutes` are certified in range. -/
def clausePosition (i : ℕ) : Point := clausePositions.getD i (0, 0)

/-- Every variable, including both lanes on each side. -/
def variableList : List Variable :=
  [.center] ++ (List.finRange 4).flatMap (fun s =>
    (List.finRange 2).map (Variable.port s)) ++
    Crossover.internalList.flatMap fun v => List.ofFn fun i : Fin 6 => Variable.copy v i

/-- Every variable is included in the finite drawing vertex list. -/
theorem mem_variableList : ∀ v, v ∈ variableList := by decide +kernel

/-- The exact literal-incidence list of the ordinary CNF formula. -/
theorem incidenceRoutes_cover :
    incidenceRoutes.map (fun e => (e.clause, e.var)) =
      formula.zipIdx.flatMap (fun ci => ci.1.map fun l => (ci.2, l.1)) := by
  decide +kernel

/-- The fixed formula and drawing have 78 clauses and 162 incidences. -/
theorem drawing_sizes : clausePositions.length = 78 ∧ incidenceRoutes.length = 162 := by
  decide +kernel

/-- Every literal incidence appears exactly once in the route list. -/
private theorem incidenceEndpoints_nodup :
    (incidenceRoutes.map fun e => (e.clause, e.var)).Nodup := by
  rw [incidenceRoutes_cover]
  simpa only [List.map_map, Function.comp_def] using
    List.nodup_flatMap_zipIdx_map (l := formula) (f := List.map Prod.fst) (by decide +kernel)

private theorem variablePositions_nodup : (variableList.map variablePosition).Nodup :=
  by decide +kernel

/-- Variable vertices have distinct positions. -/
theorem variablePosition_injective : Function.Injective variablePosition :=
  fun _ _ => List.inj_on_of_nodup_map variablePositions_nodup
    (mem_variableList _) (mem_variableList _)

/-- Clause vertices are pairwise distinct. -/
theorem clausePositions_nodup : clausePositions.Nodup := by decide +kernel

/-- No clause vertex is a variable vertex. -/
theorem variablePosition_not_mem_clauses :
    ∀ v, variablePosition v ∉ clausePositions := by decide +kernel

/-- The same drawing indexed by the explicit variable list. Only vertex labels change;
routes, clause order and the 20-unit margin are unchanged. -/
def geometry : LocalGeometry where
  size := 240
  variablePositions := variableList.map variablePosition
  clausePositions := clausePositions
  incidenceRoutes := incidenceRoutes.map fun e =>
    ⟨e.clause, variableList.idxOf e.var, e.route⟩
  terminalVariables :=
    ((List.finRange 4).flatMap (fun s => (List.finRange 2).map (s, ·))).map fun i =>
      variableList.idxOf (Variable.port i.1 i.2)
  boundaryPorts := ((List.finRange 4).flatMap (fun s => (List.finRange 2).map (s, ·))).map fun i =>
     boundaryPort i.1 i.2
  accessRoutes := ((List.finRange 4).flatMap (fun s => (List.finRange 2).map (s, ·))).map fun i =>
     accessRoute i.1 i.2

private theorem row_checked (e : IncidenceRoute Variable) (he : e ∈ incidenceRoutes) :
    IncidenceRoute.rowCheck 78 20 220 clausePosition variablePosition variableList
      incidenceRoutes e = true := by
  suffices checked : incidenceRoutes.all
      (IncidenceRoute.rowCheck 78 20 220 clausePosition variablePosition variableList
        incidenceRoutes) = true from List.all_eq_true.mp checked e he
  -- Four rows per kernel reduction bound the peak memory of each certificate.
  iterate 40 (refine List.all_eq_true_of_take_drop 4 (by decide +kernel) ?_)
  decide +kernel

/-- Exhaustive finite contact certificate for the fixed route table. -/
theorem routes_contact_check : ∀ e ∈ incidenceRoutes, ∀ f ∈ incidenceRoutes,
    e ≠ f →
      routeContactCheck (e.commonEndpoints clausePosition variablePosition f)
        e.route f.route = true :=
  (IncidenceRoute.checks_of_rowCheck mem_variableList row_checked).2.1

private theorem local_checked (e : IncidenceRoute Variable) (he : e ∈ incidenceRoutes) :
    IncidenceRoute.LocalSpec 78 20 220 clausePosition variablePosition e :=
  (IncidenceRoute.checks_of_rowCheck mem_variableList row_checked).1 e he

/-- Every route starts at its clause and ends at its variable, with a valid clause index. -/
theorem incidence_endpoints : ∀ e ∈ incidenceRoutes,
    e.clause < 78 ∧ e.route.head? = some (clausePosition e.clause) ∧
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

/-- Exactly 407 proper segments and 2192 units of total Manhattan wire length. -/
theorem route_sizes :
    (incidenceRoutes.map fun e => e.route.consecutivePairs.length).sum = 407 ∧
      (incidenceRoutes.map fun e => wireLength e.route).sum = 2192 := by decide +kernel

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
  (IncidenceRoute.checks_of_rowCheck mem_variableList row_checked).2.2.1

/-- No route visits a nonincident clause vertex. -/
theorem clause_avoidance_check : ∀ e ∈ incidenceRoutes, ∀ i : Fin 78,
    i.val ≠ e.clause → routeContactCheck [] e.route [clausePosition i] = true :=
  (IncidenceRoute.checks_of_rowCheck mem_variableList row_checked).2.2.2

/-- Complete local certificate, assembled from the checks on the original route labels. -/
theorem geometry_check : LocalGeometry.Check geometry :=
  LocalGeometry.check_of_labelled (labels := variableList) (routes := incidenceRoutes)
    (clause := IncidenceRoute.clause) (label := IncidenceRoute.var) (route := IncidenceRoute.route)
    rfl rfl mem_variableList
    variablePositions_nodup clausePositions_nodup variablePosition_not_mem_clauses
    (by decide +kernel) incidenceEndpoints_nodup local_checked routes_contact_check
    variable_avoidance_check clause_avoidance_check (by decide +kernel)

/-- All eight access routes have their prescribed endpoints and proper orthogonal segments. -/
theorem access_endpoints : ∀ s l, IsOrthogonal (accessRoute s l) ∧
    (accessRoute s l).head? = some (boundaryPort s l) ∧
      (accessRoute s l).getLast? = some (variablePosition (terminal s l)) := by decide +kernel

/-- The eight access routes are mutually disjoint. -/
theorem access_disjoint_check : ∀ p q : PairedPorts.Port, p ≠ q →
    routeContactCheck [] (accessRoute p.1 p.2) (accessRoute q.1 q.2) = true :=
  PairedPorts.access_disjoint_check

/-- Access to a port can meet an incidence route only at that port. -/
theorem access_contact_check : ∀ s l, ∀ e ∈ incidenceRoutes,
    routeContactCheck (if e.var = terminal s l then [variablePosition (terminal s l)] else [])
      (accessRoute s l) e.route = true := by decide +kernel

end Cslib.Logic.PL.CNF.PairedCrossover
