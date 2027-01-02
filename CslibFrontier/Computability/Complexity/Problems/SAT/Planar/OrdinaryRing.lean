/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Orthogonal.PairedPorts
public import CslibFrontier.Computability.Complexity.Problems.SAT.Geometry
public import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.IncidenceRoute
public import CslibFrontier.Logics.Propositional.CNF.ImplicationCycle
import CslibFrontier.Foundations.Data.List.TakeQuantifiers

/-!
# An eight-port ordinary signal ring

Eight binary implications follow the perimeter of `[20,220]²`, forcing all eight
variables to agree. Every variable has two internal literal occurrences, leaving
one external occurrence for its paired access. Unused accesses introduce no freedom.
The sixteen incidence routes are straight and have total Manhattan length 800.

## Main definitions

* `Variable`, `cyclicOrder`, `formula`: the fixed implication ring.
* `variablePosition`, `clausePositions`, `incidenceRoutes`, `geometry`: its explicit drawing.

## Main results

* `eval_formula_iff`, `eval_constant`: all ports carry one freely chosen bit.
* `internal_occurrences`: exactly two internal literal occurrences per port.
* `geometry_check`: shared `SAT.LocalGeometry.Check` certificate for the ring and accesses.

## References

This fixed template is original and reuses `CNF.implicationCycle`.
-/

@[expose] public section

namespace Cslib.Complexity.SAT.OrdinaryRing

open Cslib.Logic.PL Cslib.Logic.PL.CNF Orthogonal Cslib.Complexity.SAT

/-- One variable for each side and lane of the common paired-port interface. -/
abbrev Variable := PairedPorts.Port

/-- Cyclic geometric order, traversing the inner square clockwise. -/
def cyclicOrder : List Variable :=
  [(0, 0), (0, 1), (3, 0), (3, 1), (1, 1), (1, 0), (2, 1), (2, 0)]

/-- The eight directed implications closing the signal ring. -/
def formula : CNF Variable := implicationCycle cyclicOrder

/-- The eight common inner access positions. -/
def variablePosition (v : Variable) : Point := PairedPorts.variablePosition v.1 v.2

/-- Clause positions in precisely the order of the eight implications. -/
def clausePositions : List Point :=
  [(20, 120), (20, 220), (120, 220), (220, 220),
    (220, 120), (220, 20), (120, 20), (20, 20)]

/-- Indexed clause position, with an irrelevant out-of-range default. -/
def clausePosition (i : ℕ) : Point := clausePositions.getD i (0, 0)

/-- The sixteen clause-to-variable incidences, in clause and literal order. -/
def incidenceRoutes : List (IncidenceRoute Variable) :=
  [⟨0, (0, 0), [(20, 120), (20, 110)]⟩,
    ⟨0, (0, 1), [(20, 120), (20, 130)]⟩,
    ⟨1, (0, 1), [(20, 220), (20, 130)]⟩,
    ⟨1, (3, 0), [(20, 220), (110, 220)]⟩,
    ⟨2, (3, 0), [(120, 220), (110, 220)]⟩,
    ⟨2, (3, 1), [(120, 220), (130, 220)]⟩,
    ⟨3, (3, 1), [(220, 220), (130, 220)]⟩,
    ⟨3, (1, 1), [(220, 220), (220, 130)]⟩,
    ⟨4, (1, 1), [(220, 120), (220, 130)]⟩,
    ⟨4, (1, 0), [(220, 120), (220, 110)]⟩,
    ⟨5, (1, 0), [(220, 20), (220, 110)]⟩,
    ⟨5, (2, 1), [(220, 20), (130, 20)]⟩,
    ⟨6, (2, 1), [(120, 20), (130, 20)]⟩,
    ⟨6, (2, 0), [(120, 20), (110, 20)]⟩,
    ⟨7, (2, 0), [(20, 20), (110, 20)]⟩,
    ⟨7, (0, 0), [(20, 20), (20, 110)]⟩]

/-- All eight port variables occur in the cycle. -/
theorem mem_cyclicOrder : ∀ v : Variable, v ∈ cyclicOrder := by decide +kernel

/-- The ring holds exactly when every port carries the value of the first port. -/
theorem eval_formula_iff (σ : Variable → Bool) :
    formula.eval σ = true ↔ ∀ v, σ v = σ (0, 0) := by
  rw [formula, eval_implicationCycle]
  constructor
  · intro h v
    exact h v (mem_cyclicOrder v) (0, 0) (mem_cyclicOrder (0, 0))
  · intro h x _ y _
    exact (h x).trans (h y).symm

/-- Either constant assignment satisfies the ring. -/
theorem eval_constant (b : Bool) : formula.eval (fun _ => b) = true :=
  (eval_formula_iff _).2 fun _ => rfl

/-- Every port has exactly two internal literal occurrences. -/
theorem internal_occurrences : ∀ v : Variable, formula.vars.count v = 2 := by decide +kernel

/-- The formula has eight clauses, each of width two. -/
theorem formula_sizes : formula.length = 8 ∧ ∀ c ∈ formula, c.length = 2 := by decide +kernel

/-- Every variable is actually used, including variables with no external access in a client. -/
theorem variables_used : ∀ v : Variable, v ∈ formula.vars := by decide +kernel

/-- All literal incidences occur exactly once, in formula order. -/
theorem incidenceRoutes_cover :
    incidenceRoutes.map (fun e => (e.clause, e.var)) =
      formula.zipIdx.flatMap (fun ci => ci.1.map fun l => (ci.2, l.1)) := by decide +kernel

/-- There are eight clause positions and sixteen incidence routes. -/
theorem drawing_sizes : clausePositions.length = 8 ∧ incidenceRoutes.length = 16 := by
  decide +kernel

/-- Inner positions identify the eight variables. -/
theorem variablePosition_injective : Function.Injective variablePosition :=
  PairedPorts.variablePosition_injective

/-- Clause positions are distinct. -/
theorem clausePositions_nodup : clausePositions.Nodup := by decide +kernel

/-- Variables and clauses have different positions. -/
theorem variablePosition_not_mem_clauses :
    ∀ v : Variable, variablePosition v ∉ clausePositions := by decide +kernel

/-- The sixteen labeled incidences are distinct. -/
theorem incidenceEndpoints_nodup :
    (incidenceRoutes.map fun e => (e.clause, e.var)).Nodup := by decide +kernel

/-- The unchanged eight-port ring with numeric local vertex indices in cyclic order. -/
def geometry : LocalGeometry where
  size := 240
  variablePositions := cyclicOrder.map variablePosition
  clausePositions := clausePositions
  incidenceRoutes := incidenceRoutes.map fun e =>
    ⟨e.clause, cyclicOrder.idxOf e.var, e.route⟩
  terminalVariables := cyclicOrder.map cyclicOrder.idxOf
  boundaryPorts := cyclicOrder.map fun v => PairedPorts.boundaryPort v.1 v.2
  accessRoutes := cyclicOrder.map fun v => PairedPorts.accessRoute v.1 v.2

private theorem position_indexed : ∀ v : Variable,
    geometry.variablePosition (cyclicOrder.idxOf v) = variablePosition v := by decide +kernel

/-- Complete finite certificate for the ordinary ring and all eight accesses. -/
theorem geometry_check : LocalGeometry.Check geometry where
  vertices_nodup := by decide +kernel
  vertices_bounds := by decide +kernel
  incidences_nodup := by decide +kernel
  rows e he := by
    suffices h : geometry.incidenceRoutes.all
        (fun e => decide (LocalGeometry.RowCheck geometry e)) = true from
      of_decide_eq_true (List.all_eq_true.mp h e he)
    iterate 2 (refine List.all_eq_true_of_take_drop 6 (by decide +kernel) ?_)
    decide +kernel
  access := by decide +kernel

private theorem indexed_mem (e : IncidenceRoute Variable) (he : e ∈ incidenceRoutes) :
    ⟨e.clause, cyclicOrder.idxOf e.var, e.route⟩ ∈ geometry.incidenceRoutes :=
  List.mem_map.mpr ⟨e, he, rfl⟩

private theorem index_injective : Function.Injective (fun v : Variable => cyclicOrder.idxOf v) := by
  intro v w h
  change cyclicOrder.idxOf v = _ at h
  apply variablePosition_injective
  rw [← position_indexed v, ← position_indexed w, h]

private theorem index_lt : ∀ v : Variable,
    cyclicOrder.idxOf v < geometry.variablePositions.length := by decide +kernel

private theorem commonEndpoints_indexed (e f : IncidenceRoute Variable) :
    geometry.commonEndpoints ⟨e.clause, cyclicOrder.idxOf e.var, e.route⟩
      ⟨f.clause, cyclicOrder.idxOf f.var, f.route⟩ =
    e.commonEndpoints clausePosition variablePosition f := by
  simp only [LocalGeometry.commonEndpoints, IncidenceRoute.commonEndpoints, index_injective.eq_iff,
    position_indexed]
  rfl

/-- Every incidence has its prescribed clause and variable endpoints. -/
theorem incidence_endpoints : ∀ e ∈ incidenceRoutes,
    e.clause < 8 ∧ e.route.head? = some (clausePosition e.clause) ∧
      e.route.getLast? = some (variablePosition e.var) := by
  intro e he
  obtain ⟨hc, -, hh, hl⟩ := LocalGeometry.incidence_endpoints geometry_check (indexed_mem e he)
  exact ⟨hc, hh, by simpa only [position_indexed] using hl⟩

/-- All sixteen incidence routes are straight segments. -/
theorem incidence_pair : ∀ e ∈ incidenceRoutes,
    e.route = [clausePosition e.clause, variablePosition e.var] := by decide +kernel

/-- Every incidence is properly orthogonal. -/
theorem incidence_orthogonal : ∀ e ∈ incidenceRoutes, IsOrthogonal e.route := by
  intro e he
  exact LocalGeometry.incidence_orthogonal geometry_check (indexed_mem e he)

/-- Listed incidence vertices are distinct within each route. -/
theorem incidence_points_nodup : ∀ e ∈ incidenceRoutes, e.route.Nodup := by
  intro e he
  exact (LocalGeometry.incidence_isSimple geometry_check (indexed_mem e he)).1

/-- Every incidence is continuously simple. -/
theorem incidence_isSimple {e : IncidenceRoute Variable} (he : e ∈ incidenceRoutes) :
    IsSimple e.route := LocalGeometry.incidence_isSimple geometry_check (indexed_mem e he)

/-- All listed core points lie in `[20,220]²`. -/
theorem core_bounds : ∀ e ∈ incidenceRoutes, ∀ p ∈ e.route,
    20 ≤ p.1 ∧ p.1 ≤ 220 ∧ 20 ≤ p.2 ∧ p.2 ≤ 220 := by
  intro e he
  exact (geometry_check.rows _ (indexed_mem e he)).bounds

/-- Every variable lies in the inner core square. -/
theorem variable_bounds : ∀ v : Variable,
    20 ≤ (variablePosition v).1 ∧ (variablePosition v).1 ≤ 220 ∧
      20 ≤ (variablePosition v).2 ∧ (variablePosition v).2 ≤ 220 := by decide +kernel

/-- Every clause lies in the inner core square. -/
theorem clause_bounds : ∀ p ∈ clausePositions,
    20 ≤ p.1 ∧ p.1 ≤ 220 ∧ 20 ≤ p.2 ∧ p.2 ≤ 220 := by decide +kernel

/-- The full continuous core support lies strictly inside the outer cell. -/
theorem core_support_interior {e : IncidenceRoute Variable} (he : e ∈ incidenceRoutes)
    {p : ℝ × ℝ} (hp : p ∈ support e.route) :
    0 < p.1 ∧ p.1 < 240 ∧ 0 < p.2 ∧ p.2 < 240 := by
  have h := support_subset_openCell (r := 120) (c := (0, 0)) (fun q hq => by
    have ⟨h1, h2, h3, h4⟩ := core_bounds e he q hq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Int.cast_lt.mpr (by omega)) hp
  simpa only [openCell, Set.mem_ofPred_eq, show (2 * (120 : ℤ) * 0 : ℤ) = 0 from rfl,
    show (2 * (120 : ℤ) * (0 + 1) : ℤ) = 240 from rfl, Int.cast_zero, Int.cast_ofNat] using h

/-- Finite certificate of all permitted contacts between distinct incidences. -/
theorem routes_contact_check : ∀ e ∈ incidenceRoutes, ∀ f ∈ incidenceRoutes, e ≠ f →
    routeContactCheck (e.commonEndpoints clausePosition variablePosition f)
      e.route f.route = true := by
  intro e he f hf hne
  have hne' : (⟨e.clause, cyclicOrder.idxOf e.var, e.route⟩ : LocalIncidence) ≠
      ⟨f.clause, cyclicOrder.idxOf f.var, f.route⟩ := by
    intro h
    apply hne
    exact IncidenceRoute.ext (congrArg LocalIncidence.clauseIndex h)
      (index_injective (congrArg LocalIncidence.variableIndex h))
      (congrArg LocalIncidence.route h)
  have h := (geometry_check.rows _ (indexed_mem e he)).routes_contact_check
    _ (indexed_mem f hf) hne'
  simpa only [commonEndpoints_indexed] using h

/-- Continuous contacts between distinct incidences are shared graph endpoints. -/
theorem routes_contact {e f : IncidenceRoute Variable}
    (he : e ∈ incidenceRoutes) (hf : f ∈ incidenceRoutes) (hne : e ≠ f)
    {p : ℝ × ℝ} (hp : p ∈ support e.route) (hq : p ∈ support f.route) :
    ∃ q ∈ e.commonEndpoints clausePosition variablePosition f, p = realPoint q :=
  routeContactCheck_sound (routes_contact_check e he f hf hne) hp hq

/-- Finite certificate excluding nonincident variable vertices. -/
theorem variable_avoidance_check : ∀ e ∈ incidenceRoutes, ∀ v : Variable, v ≠ e.var →
    routeContactCheck [] e.route [variablePosition v] = true := by
  intro e he v hv
  have h := (geometry_check.rows _ (indexed_mem e he)).variable_avoidance_check
    ⟨cyclicOrder.idxOf v, index_lt v⟩ (fun h => hv (index_injective h))
  simpa only [position_indexed] using h

/-- Finite certificate excluding nonincident clause vertices. -/
theorem clause_avoidance_check : ∀ e ∈ incidenceRoutes, ∀ i : Fin 8, i.val ≠ e.clause →
    routeContactCheck [] e.route [clausePosition i] = true := by
  intro e he i hi
  exact (geometry_check.rows _ (indexed_mem e he)).clause_avoidance_check i hi

/-- Incidences avoid every nonincident variable over their full real support. -/
theorem variable_not_mem_support {e : IncidenceRoute Variable} (he : e ∈ incidenceRoutes)
    {v : Variable} (hv : v ≠ e.var) : realPoint (variablePosition v) ∉ support e.route :=
  not_mem_support_of_routeContactCheck (variable_avoidance_check e he v hv)

/-- Incidences avoid every nonincident clause over their full real support. -/
theorem clause_not_mem_support {e : IncidenceRoute Variable} (he : e ∈ incidenceRoutes)
    {i : Fin 8} (hi : i.val ≠ e.clause) : realPoint (clausePosition i) ∉ support e.route :=
  not_mem_support_of_routeContactCheck (clause_avoidance_check e he i hi)

private theorem access_indexed : ∀ s l,
    geometry.accessRoutes.getD (cyclicOrder.idxOf (s, l)) [] = PairedPorts.accessRoute s l ∧
    geometry.terminalVariables.getD (cyclicOrder.idxOf (s, l)) 0 =
      cyclicOrder.idxOf (s, l) := by decide +kernel

/-- Finite certificate that access touches the core only at its own variable. -/
theorem access_contact_check : ∀ s l, ∀ e ∈ incidenceRoutes,
    routeContactCheck (if e.var = (s, l) then [variablePosition (s, l)] else [])
      (PairedPorts.accessRoute s l) e.route = true := by
  intro s l e he
  let i : Fin geometry.accessRoutes.length := ⟨cyclicOrder.idxOf (s, l), index_lt _⟩
  have h := geometry_check.access.contact_check i _ (indexed_mem e he)
  simpa only [i, (access_indexed s l).1, (access_indexed s l).2,
    index_injective.eq_iff, position_indexed]
    using h

/-- Every access/core contact is its designated variable endpoint. -/
theorem access_contact {s : Fin 4} {l : Fin 2} {e : IncidenceRoute Variable}
    (he : e ∈ incidenceRoutes) {p : ℝ × ℝ}
    (hp : p ∈ support (PairedPorts.accessRoute s l)) (hq : p ∈ support e.route) :
    e.var = (s, l) ∧ p = realPoint (variablePosition (s, l)) :=
  routeContactCheck_ite_sound (access_contact_check s l e he) hp hq

/-- Finite certificate excluding every other variable from an access. -/
theorem access_variable_avoidance_check : ∀ s l, ∀ v : Variable, v ≠ (s, l) →
    routeContactCheck [] (PairedPorts.accessRoute s l) [variablePosition v] = true := by
  intro s l v hv
  let i : Fin geometry.accessRoutes.length := ⟨cyclicOrder.idxOf (s, l), index_lt _⟩
  let j : Fin geometry.variablePositions.length := ⟨cyclicOrder.idxOf v, index_lt _⟩
  have hne : j.val ≠ geometry.terminalVariables.getD i 0 := by
    change cyclicOrder.idxOf v ≠ geometry.terminalVariables.getD (cyclicOrder.idxOf (s, l)) 0
    rw [(access_indexed s l).2]
    exact fun h => hv (index_injective h)
  have h := geometry_check.access.variable_avoidance_check i j hne
  simpa only [i, j, (access_indexed s l).1, position_indexed] using h

/-- Finite certificate excluding every clause from every access. -/
theorem access_clause_avoidance_check : ∀ s l, ∀ p ∈ clausePositions,
    routeContactCheck [] (PairedPorts.accessRoute s l) [p] = true := by
  intro s l p hp
  let i : Fin geometry.accessRoutes.length := ⟨cyclicOrder.idxOf (s, l), index_lt _⟩
  have h := geometry_check.access.clause_avoidance_check i p hp
  simpa only [i, (access_indexed s l).1] using h

/-- Access avoids every other variable over its full real support. -/
theorem access_variable_not_mem {s : Fin 4} {l : Fin 2} {v : Variable} (hv : v ≠ (s, l)) :
    realPoint (variablePosition v) ∉ support (PairedPorts.accessRoute s l) :=
  not_mem_support_of_routeContactCheck (access_variable_avoidance_check s l v hv)

/-- Access avoids every clause over its full real support. -/
theorem access_clause_not_mem {s : Fin 4} {l : Fin 2} {p : Point} (hp : p ∈ clausePositions) :
    realPoint p ∉ support (PairedPorts.accessRoute s l) :=
  not_mem_support_of_routeContactCheck (access_clause_avoidance_check s l p hp)

/-- The sixteen incidence segments have total Manhattan length 800. -/
theorem route_sizes :
    (incidenceRoutes.map fun e => e.route.consecutivePairs.length).sum = 16 ∧
      (incidenceRoutes.map fun e => wireLength e.route).sum = 800 := by decide +kernel

end Cslib.Complexity.SAT.OrdinaryRing
